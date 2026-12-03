//! Unfolds calls of imports whose templates hold local procedures, before lowering. See [`Core::Unfolded`].
//!
//! Most templates are expanded while a call is lowered. A template that holds a `letrec` of procedures, such as the loop of
//! `for-each`, is expanded here instead, into [`Core`]:
//!
//! ```text
//! (for-each (lambda (x) (show x)) xs)
//!   =>   (let ((ys xs))
//!          (letrec ((each (lambda (ys) (if (null? ys) (void) (let ((_ (let ((x (car ys))) (show x)))) (each (cdr ys)))))))
//!            (each ys)))
//! ```
//!
//! A lambda argument that the expansion calls once, with the right number of arguments, takes the place of that call. Its body
//! becomes part of the loop, so the loop makes no closure and calls nothing. The body is then also part of the code around the call.
//! A `call/cc` whose continuation the body calls can become a block, as it does for a named `let`. See [`crate::lower`].
//!
//! An expansion keeps only what the call evaluates: an `if` whose test is a constant keeps one branch. A `for-each` with one list
//! keeps only the loop for one list.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::string::{self, Strings};
use ragwort_types::symbol::Symbols;
use ragwort_vm::Intrinsic;

use crate::keyword::CallShape;
use crate::module::{Binding, Import, Inline, Target, Unit, interned};
use crate::{CompileError, Core, Guard, Lambda, Place, Position, Prim, Unfolded, Var};

/// Returns a copy of `core` in which each call of an import that unfolds is replaced by its expansion. Returns `None` if `core` has
/// no such call.
pub(crate) fn unfold<'gc>(mc: &Mutation<'gc>, core: &Core<'gc>, unit: Option<&Unit<'_, 'gc>>) -> Result<Option<Core<'gc>>, CompileError> {
    let mut todo = vec![core];
    let mut found = false;
    while let Some(part) = todo.pop() {
        if unfolds(mc, part, unit).is_some() {
            found = true;
            break;
        }
        part.parts(&mut todo);
    }
    if !found {
        return Ok(None);
    }
    let mut copy = core.copy();
    let (next_var, next_lambda) = copy.unused();
    let mut supply = Fresh { next_var, next_lambda };
    let mut todo = vec![&mut copy];
    while let Some(part) = todo.pop() {
        if let Some((import, inline)) = unfolds(mc, part, unit) {
            *part = expand(mc, import, inline, part, &mut supply)?;
        }
        part.parts_mut(&mut todo);
    }
    Ok(Some(copy))
}

/// Returns the import that `core` calls and its template, if `core` is a call that unfolds.
fn unfolds<'gc>(mc: &Mutation<'gc>, core: &Core<'gc>, unit: Option<&Unit<'_, 'gc>>) -> Option<(Import<'gc>, &'gc Inline)> {
    let Core::App(function, args, _) = core else { return None };
    let import = match &**function {
        Core::Import(import) => *import,
        Core::Global(name, _) => match unit?.binding(*name)? {
            Binding::Import(import) => import,
            Binding::Slot(_) => return None,
        },
        _ => return None,
    };
    // A call of a keyword procedure goes to its core procedure when it is lowered.
    if CallShape::of_import(mc, import).is_some() {
        return None;
    }
    Some((import, import.unfolded(mc, args.len())?))
}

/// Unused variable numbers and lambda IDs.
struct Fresh {
    next_var: u32,
    next_lambda: u32,
}

/// Returns the expansion of `call`, a call of `import` with the template `inline`. The arguments are moved out of `call`.
fn expand<'gc>(mc: &Mutation<'gc>, import: Import<'gc>, inline: &Inline, call: &mut Core<'gc>, supply: &mut Fresh) -> Result<Core<'gc>, CompileError> {
    let Core::App(_, args, at) = call else { unreachable!("only a call unfolds") };
    let (args, at) = (std::mem::take(args), *at);
    let strings = Strings::new(mc);
    let name = Symbols::of_arena(mc)?.intern_str(&strings, import.name).map_err(|_| CompileError::OutOfMemory)?.value(mc);
    let origin = match inline.origin() {
        Some((file, line)) => Some((string::from_str(&strings, file).map_err(|_| CompileError::OutOfMemory)?.value(), line)),
        None => None,
    };
    let file = origin.map(|(file, _)| file);
    let mut build = Build { mc, import, supply, file, at: None, failed: false };
    let mut body = inline.expand(&mut build, args);
    if build.failed {
        return Err(CompileError::OutOfMemory);
    }
    if let Core::Let(binds, body) = &mut body {
        inline_lambdas(binds, body);
    }
    Ok(Core::Unfolded(Unfolded { name, origin, body: Box::new(body), at }))
}

/// Puts each lambda that `binds` binds in the place of its one call in `body`, if `body` uses it only there. The lambda's binding is
/// removed. Making a lambda has no effect, so the other bindings are evaluated as before.
fn inline_lambdas<'gc>(binds: &mut Vec<(Var, Core<'gc>)>, body: &mut Core<'gc>) {
    let mut index = 0;
    while index < binds.len() {
        let (var, init) = &binds[index];
        let inlined = matches!(init, Core::Lambda(lambda) if lambda.optional == 0 && lambda.rest.is_none() && called_once(body, *var, lambda.params.len()));
        if !inlined {
            index += 1;
            continue;
        }
        let (var, mut init) = binds.remove(index);
        let Core::Lambda(lambda) = &mut init else { unreachable!("only a lambda is inlined") };
        replace_call(body, var, lambda);
    }
}

/// Returns whether `body` uses `var` exactly once, as the procedure of a call with `count` arguments.
fn called_once(body: &Core<'_>, var: Var, count: usize) -> bool {
    let (mut uses, mut calls) = (0, 0);
    let mut todo = vec![body];
    while let Some(core) = todo.pop() {
        match core {
            Core::Ref(Place::Local(used)) | Core::Set(Place::Local(used), _) if *used == var => uses += 1,
            Core::App(function, args, _) if matches!(**function, Core::Ref(Place::Local(used)) if used == var) && args.len() == count => calls += 1,
            _ => {}
        }
        core.parts(&mut todo);
    }
    uses == 1 && calls == 1
}

/// Replaces the call of `var` in `body` with a `let` that binds the parameters of `lambda` to the call's arguments around the body of
/// `lambda`. The parameters and the body are moved out of `lambda`.
fn replace_call<'gc>(body: &mut Core<'gc>, var: Var, lambda: &mut Lambda<'gc>) {
    let mut todo = vec![body];
    while let Some(core) = todo.pop() {
        if let Core::App(function, args, _) = core
            && matches!(**function, Core::Ref(Place::Local(used)) if used == var)
        {
            let binds = std::mem::take(&mut lambda.params).into_iter().zip(std::mem::take(args)).collect();
            let inner = std::mem::replace(&mut lambda.body, Box::new(Core::Quote(Value::VOID)));
            *core = Core::Let(binds, inner);
            return;
        }
        core.parts_mut(&mut todo);
    }
}

/// Builds the expansion of a template as [`Core`].
struct Build<'x, 'gc> {
    mc: &'x Mutation<'gc>,
    /// The import whose template is expanded. The template reads its module's variables.
    import: Import<'gc>,
    supply: &'x mut Fresh,
    /// The file of the procedure's definition, as a string. The positions of the expansion are lines of this file.
    file: Option<Value<'gc>>,
    /// The position of the next operation.
    at: Option<Position<'gc>>,
    /// Whether a string constant of the template could not be made, for lack of memory.
    failed: bool,
}

impl<'gc> Target<'gc> for Build<'_, 'gc> {
    type Expr = Core<'gc>;

    fn fresh(&mut self) -> Var {
        let var = Var(self.supply.next_var);
        self.supply.next_var = self.supply.next_var.checked_add(1).expect("fewer than 2^32 variables");
        var
    }

    fn line(&mut self, line: u32) {
        // A position whose source is a string holds a line number in `offset`, not a byte offset.
        self.at = match self.file {
            Some(file) if line != 0 => Some(Position { source: file, offset: line }),
            _ => None,
        };
    }

    fn quote(&mut self, value: Value<'gc>) -> Core<'gc> {
        Core::Quote(value)
    }

    fn text(&mut self, text: &str) -> Core<'gc> {
        let made = string::from_str(&Strings::new(self.mc), text);
        if made.is_err() {
            self.failed = true;
        }
        Core::Quote(made.map_or(Value::FALSE, |made| made.value()))
    }

    fn symbol(&mut self, name: &str, keyword: bool) -> Core<'gc> {
        let value = interned(self.mc, name, keyword);
        if value.is_none() {
            self.failed = true;
        }
        Core::Quote(value.unwrap_or(Value::FALSE))
    }

    fn local(&mut self, var: Var) -> Core<'gc> {
        Core::Ref(Place::Local(var))
    }

    fn slot(&mut self, slot: u32) -> Core<'gc> {
        Core::Quote(self.import.variable(self.mc, slot).expect("a template expands only when its module's variables are defined"))
    }

    fn bind(&mut self, binds: Vec<(Var, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
        Core::Let(binds, Box::new(body))
    }

    /// Keeps only the branch that a constant test selects.
    fn branch(&mut self, test: Core<'gc>, then: Core<'gc>, other: Core<'gc>) -> Core<'gc> {
        match test {
            Core::Quote(value) if value.is_false() => other,
            Core::Quote(_) => then,
            test => Core::If(Box::new(test), Box::new(then), Box::new(other)),
        }
    }

    fn switch(&mut self, index: Core<'gc>, arms: Vec<Core<'gc>>, other: Core<'gc>) -> Core<'gc> {
        Core::Switch(Box::new(index), arms, Box::new(other))
    }

    fn guard(&mut self, var: Var, traced: bool, body: Core<'gc>, handler: Core<'gc>) -> Core<'gc> {
        Core::Guard(Box::new(Guard { var, body, handler, traced }))
    }

    /// Answers `null?` of a constant at once, so that a test of an empty rest list selects a branch.
    fn prim(&mut self, prim: Prim, args: Vec<Core<'gc>>) -> Core<'gc> {
        if let (Prim::Intrinsic(Intrinsic::IsNull), [Core::Quote(value)]) = (prim, args.as_slice()) {
            let answer = if *value == Value::NULL {
                Value::TRUE
            } else {
                Value::FALSE
            };
            return Core::Quote(answer);
        }
        Core::Intrinsic(prim, args, self.at)
    }

    fn apply(&mut self, prim: Prim, args: Vec<Core<'gc>>) -> Core<'gc> {
        Core::ApplyIntrinsic(prim, args, self.at)
    }

    /// Calls `procedure`. A lambda called with as many arguments as it has parameters becomes a `let`.
    fn call(&mut self, mut procedure: Core<'gc>, args: Vec<Core<'gc>>) -> Core<'gc> {
        if let Core::Lambda(lambda) = &mut procedure
            && lambda.optional == 0
            && lambda.rest.is_none()
            && lambda.params.len() == args.len()
        {
            let binds = std::mem::take(&mut lambda.params).into_iter().zip(args).collect();
            let body = std::mem::replace(&mut lambda.body, Box::new(Core::Quote(Value::VOID)));
            return Core::Let(binds, body);
        }
        Core::App(Box::new(procedure), args, self.at)
    }

    fn procedures(&mut self, procedures: Vec<(Var, Vec<Var>, Core<'gc>)>, body: Core<'gc>) -> Core<'gc> {
        let mut binds = Vec::with_capacity(procedures.len());
        for (var, params, procedure) in procedures {
            let id = self.supply.next_lambda;
            self.supply.next_lambda = self.supply.next_lambda.checked_add(1).expect("fewer than 2^32 lambdas");
            let lambda = Lambda { id, optional: 0, params, rest: None, body: Box::new(procedure), name: None, at: None };
            binds.push((var, Core::Lambda(lambda)));
        }
        Core::Letrec(binds, Box::new(body))
    }

    fn is_constant(&self, expr: &Core<'gc>) -> bool {
        matches!(expr, Core::Quote(_))
    }

    fn copy(&mut self, expr: &Core<'gc>) -> Core<'gc> {
        expr.copy()
    }
}
