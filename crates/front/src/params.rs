//! The `params` pass: expands the forms that `lower` keeps as written into plain [`L0`]. It always runs, right after `lower`, so no
//! other pass and no back end sees these forms.
//!
//! - A [`Node::OptionalLambda`] becomes a plain lambda that evaluates the defaults. With keyword parameters, that lambda is the core
//!   of a keyword procedure, and the intrinsic `keyword-procedure` wraps it.
//! - A [`Node::Case`] becomes one lambda that calls the clause that takes the number of arguments.
//! - A [`Node::KeywordApp`] calls the core of its callee directly when the callee is a known keyword procedure that accepts the
//!   arguments. Otherwise it becomes a `keyword-apply`. A plain call of a known keyword procedure takes the same path.
//!
//! A keyword procedure is known when it is a variable of the module, an import, or a variable that a `letrec` binds and nothing
//! assigns. A module defines the core in a variable of its own, so other modules can call it directly too.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::symbol::Keyword;
use ragwort_vm::frame::MAX_PARAMS;
use ragwort_vm::{Intrinsic, Request};

use crate::hash::{HashMap, HashSet};
use crate::ir::Supply;
use crate::ir::l0::{self, Call, Callee, Function, Id, L0, Node};
use crate::keyword::{self, CallShape};
use crate::lower::import_node;
use crate::module::{Import, Unit};
use crate::{CompileError, Place, Prim, SlotOp, Var};

#[cfg(test)]
#[path = "tests/params.rs"]
mod tests;

/// Expands the declarative forms of the form at `root`. `calls` are the calls that `lower` listed. A call that now goes to the core of
/// an imported keyword procedure is listed as a call of that core. A call that became anything else is no longer listed.
pub(crate) fn run<'id, 'gc>(
    mc: &Mutation<'gc>,
    tree: &mut L0<'id, 'gc>,
    root: Id<'id>,
    calls: &mut Vec<Call<'id, 'gc>>,
    supply: &mut Supply,
    unit: Option<&Unit<'_, 'gc>>,
) -> Result<(), CompileError> {
    let declared = tree.nodes().iter().any(|node| matches!(node, Node::OptionalLambda(..) | Node::KeywordApp(..) | Node::Case(..)));
    let listed_keyword = calls.iter().any(|call| keyword_callee(mc, unit, call.callee));
    if !declared && !listed_keyword {
        return Ok(());
    }
    let mut pass = Params { mc, tree, supply, unit, keyword_procedures: HashMap::default() };
    let found = if declared {
        pass.find(root)
    } else {
        Found::default()
    };
    pass.keyword_procedures(&found);
    // Lambdas that are the core of a keyword procedure that a `letrec` or a module definition binds. The binding builds the keyword
    // procedure around the core.
    let mut cores: HashSet<Id<'id>> = HashSet::default();
    for &letrec in &found.letrecs {
        let Node::Letrec(binds, _) = pass.tree[letrec] else { continue };
        for &(var, init) in &pass.tree[binds] {
            if pass.keyword_procedures.contains_key(&var) {
                cores.insert(init);
            }
        }
    }
    for &(_, value, _) in &found.definitions {
        cores.insert(value);
    }
    for &at in &found.optionals {
        pass.optional(at, cores.contains(&at))?;
    }
    for &at in &found.cases {
        pass.case(at)?;
    }
    // The calls to expand, each with its listing, if it has one.
    let mut listings: HashMap<Id<'id>, usize> = HashMap::default();
    for (index, call) in calls.iter().enumerate() {
        listings.insert(call.at, index);
    }
    let mut relisted: Vec<Option<Call<'id, 'gc>>> = calls.iter().copied().map(Some).collect();
    let mut keyword_calls = found.keyword_apps.clone();
    for call in calls.iter() {
        if matches!(pass.tree[call.at], Node::App(..)) && keyword_callee(mc, unit, call.callee) {
            keyword_calls.push(call.at);
        }
    }
    for &(at, var) in &found.local_apps {
        if pass.keyword_procedures.contains_key(&var) {
            keyword_calls.push(at);
        }
    }
    for at in keyword_calls {
        let listing = listings.get(&at).copied();
        let callee = listing.map(|index| calls[index].callee);
        let core = pass.keyword_call(at, callee)?;
        if let Some(index) = listing {
            relisted[index] = core.map(|(app, import)| Call { at: app, callee: Callee::Import(import) });
        }
    }
    for &letrec in &found.letrecs {
        pass.letrec(letrec)?;
    }
    for &(at, value, procedure) in &found.definitions {
        pass.define(at, value, procedure)?;
    }
    calls.clear();
    calls.extend(relisted.into_iter().flatten());
    Ok(())
}

/// Returns whether `callee` is a keyword procedure whose core is known.
fn keyword_callee<'gc>(mc: &Mutation<'gc>, unit: Option<&Unit<'_, 'gc>>, callee: Callee<'gc>) -> bool {
    match callee {
        Callee::Variable(slot) => unit.is_some_and(|unit| unit.keyword_core(slot).is_some()),
        Callee::Import(import) => CallShape::of_import(mc, import).is_some(),
    }
}

/// The nodes that the pass expands, found in one walk of the form.
#[derive(Default)]
struct Found<'id> {
    optionals: Vec<Id<'id>>,
    cases: Vec<Id<'id>>,
    keyword_apps: Vec<Id<'id>>,
    /// The calls whose callee is a local variable, with the variable.
    local_apps: Vec<(Id<'id>, Var)>,
    /// The `letrec`s that bind a keyword procedure.
    letrecs: Vec<Id<'id>>,
    /// The definitions of the module's keyword procedures: the store, the lambda, and the procedure's variable.
    definitions: Vec<(Id<'id>, Id<'id>, u32)>,
    /// The local variables that the form assigns.
    assigned: HashSet<Var>,
}

/// A keyword procedure that the pass can identify at a call, with its call shape. A call that matches the shape passes its arguments
/// directly to the core procedure.
enum Direct<'gc> {
    /// The core is read from this place. It is a local variable for a procedure bound by `letrec`, and a slot for a procedure of this module.
    Own(Place, CallShape<'gc>),
    /// The core is an export of another module.
    Import(Import<'gc>, CallShape<'gc>),
}

impl<'gc> Direct<'gc> {
    fn shape(&self) -> &CallShape<'gc> {
        let (Direct::Own(_, shape) | Direct::Import(_, shape)) = self;
        shape
    }
}

struct Params<'p, 'id, 'gc> {
    mc: &'p Mutation<'gc>,
    tree: &'p mut L0<'id, 'gc>,
    supply: &'p mut Supply,
    unit: Option<&'p Unit<'p, 'gc>>,
    /// Keyword procedures bound by a `letrec` in the form. The key is the procedure's variable. The value is the variable that holds
    /// its core, and its call shape.
    ///
    /// A variable that the form assigns is left out, because a call of it may reach a different procedure.
    keyword_procedures: HashMap<Var, (Var, CallShape<'gc>)>,
}

impl<'id, 'gc> Params<'_, 'id, 'gc> {
    /// Walks the form at `root` once and returns the nodes to expand.
    fn find(&self, root: Id<'id>) -> Found<'id> {
        let tree = &*self.tree;
        let mut found = Found::default();
        for id in tree.deep(root) {
            match tree[id] {
                Node::OptionalLambda(..) => found.optionals.push(id),
                Node::Case(..) => found.cases.push(id),
                Node::KeywordApp(..) => found.keyword_apps.push(id),
                Node::App(callee, _) => {
                    if let Node::Ref(var) = tree[callee] {
                        found.local_apps.push((id, var));
                    }
                }
                Node::Set(var, _) => {
                    found.assigned.insert(var);
                }
                Node::Letrec(binds, _) => {
                    if tree[binds].iter().any(|&(_, init)| self.keyworded(init)) {
                        found.letrecs.push(id);
                    }
                }
                Node::Intrinsic(Prim::Slot(SlotOp::Store | SlotOp::StoreChecked, slot), args) => {
                    if let &[value] = &tree[args]
                        && self.keyworded(value)
                        && self.unit.is_some_and(|unit| unit.keyword_definition(slot).is_some())
                    {
                        found.definitions.push((id, value, slot));
                    }
                }
                _ => {}
            }
        }
        found
    }

    /// Returns whether `id` is an optional lambda with keyword parameters.
    fn keyworded(&self, id: Id<'id>) -> bool {
        let Node::OptionalLambda(_, formals) = self.tree[id] else { return false };
        self.tree[formals].iter().any(|formal| formal.keyword.is_some())
    }

    /// Records the keyword procedures that the `letrec`s of `found` bind, unless the form assigns their variables.
    fn keyword_procedures(&mut self, found: &Found<'id>) {
        for &letrec in &found.letrecs {
            let Node::Letrec(binds, _) = self.tree[letrec] else { continue };
            for &(var, init) in &self.tree[binds] {
                if found.assigned.contains(&var) || !self.keyworded(init) {
                    continue;
                }
                let Node::OptionalLambda(fun, formals) = self.tree[init] else { continue };
                let shape = CallShape::of(self.mc, &described(self.tree, formals), self.tree[fun].rest.is_some());
                let core = self.supply.fresh_var();
                self.keyword_procedures.insert(var, (core, shape));
            }
        }
    }

    /// Sets the source site of the nodes added from now on to that of `id`.
    fn at(&mut self, id: Id<'id>) {
        let site = self.tree.site(id);
        self.tree.at(site);
    }

    /// Replaces the node at `id` with the node at `made`.
    fn replace(&mut self, id: Id<'id>, made: Id<'id>) {
        let node = self.tree[made];
        self.tree.set(id, node);
    }

    /// Expands the optional lambda at `at` into a plain lambda. If `core` is set, or the lambda has no keyword parameters, the plain
    /// lambda is the result. Otherwise the result is a keyword procedure around it.
    ///
    /// The plain lambda takes the keyword parameters first, in sorted order, and then the positional parameters.
    ///
    /// A parameter with a default is received in a fresh variable. The body is wrapped in a `let` that binds the parameter: to its
    /// default if the received value is unsupplied, and to the received value otherwise. These `let`s nest in written order, so a
    /// default can refer to earlier parameters.
    ///
    /// For `(lambda (a [b (+ a 1)]) body)` the result is `(lambda (a b0) (let ([b (if (eq? b0 #<unsupplied>) (+ a 1) b0)]) body))`.
    fn optional(&mut self, at: Id<'id>, core: bool) -> Result<(), CompileError> {
        let Node::OptionalLambda(fun, formals) = self.tree[at] else { return Ok(()) };
        self.at(at);
        let Function { id, params, rest, mut body, .. } = self.tree[fun];
        let written: Vec<Var> = self.tree[params].to_vec();
        let formals: Vec<l0::Formal<'id, 'gc>> = self.tree[formals].to_vec();
        // A parameter with a default is received in a fresh variable. Any other parameter is received in its own variable.
        let mut raws = Vec::with_capacity(written.len());
        for (formal, &var) in formals.iter().zip(&written) {
            let raw = if formal.default.is_some() {
                self.supply.fresh_var()
            } else {
                var
            };
            raws.push(raw);
        }
        for ((formal, &var), &raw) in formals.iter().zip(&written).zip(&raws).rev() {
            let Some(default) = formal.default else { continue };
            let operands = [self.tree.add(Node::Ref(raw)), self.tree.add(Node::Quote(Value::UNSUPPLIED))];
            let operands = self.tree.list(operands);
            let missing = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
            let given = self.tree.add(Node::Ref(raw));
            let value = self.tree.add(Node::If(missing, default, given));
            let binds = self.tree.list([(var, value)]);
            body = self.tree.add(Node::Let(binds, body));
        }
        let described: Vec<keyword::Param<'gc>> = formals.iter().map(|formal| keyword::Param { keyword: formal.keyword, optional: formal.default.is_some() }).collect();
        let shape = CallShape::of(self.mc, &described, rest.is_some());
        let ordered: Vec<Var> = keyword::order(self.mc, &described).into_iter().map(|index| raws[index]).collect();
        let optional = u32::try_from(shape.optional).map_err(|_| CompileError::TooManyOptional(id))?;
        let params = self.tree.list(ordered);
        self.tree[fun] = Function { id, params, optional, refused: 0, rest, body };
        if shape.keywords.is_empty() || core {
            self.tree.set(at, Node::Lambda(fun));
            return Ok(());
        }
        let plain = self.tree.add(Node::Lambda(fun));
        let core = self.supply.fresh_var();
        let procedure = self.procedure(&shape, Place::Local(core))?;
        let binds = self.tree.list([(core, plain)]);
        self.tree.set(at, Node::Let(binds, procedure));
        Ok(())
    }

    /// Builds a keyword procedure. Its core procedure is read from `core`, and `shape` describes the arguments it accepts.
    ///
    /// A keyword procedure holds two procedures:
    /// - The core, which takes every keyword value and then the positional arguments.
    /// - A plain procedure for calls without keywords. It calls the core with the unsupplied value for each keyword. A procedure with a required keyword has no plain procedure.
    fn procedure(&mut self, shape: &CallShape<'gc>, core: Place) -> Result<Id<'id>, CompileError> {
        let mc = self.mc;
        let plain = if shape.keywords.iter().any(|&(_, required)| required) {
            self.tree.add(Node::Quote(Value::FALSE))
        } else {
            let params: Vec<Var> = (0..shape.required + shape.optional).map(|_| self.supply.fresh_var()).collect();
            let rest = if shape.rest {
                Some(self.supply.fresh_var())
            } else {
                None
            };
            let callee = self.read(core);
            let mut passed = Vec::with_capacity(shape.keywords.len() + params.len() + 2);
            for _ in &shape.keywords {
                passed.push(self.tree.add(Node::Quote(Value::UNSUPPLIED)));
            }
            for &param in &params {
                passed.push(self.tree.add(Node::Ref(param)));
            }
            let body = match rest {
                None => {
                    let passed = self.tree.list(passed);
                    self.tree.add(Node::App(callee, passed))
                }
                Some(rest) => {
                    passed.insert(0, callee);
                    passed.push(self.tree.add(Node::Ref(rest)));
                    let passed = self.tree.list(passed);
                    self.tree.add(Node::Intrinsic(Prim::Request(Request::Apply), passed))
                }
            };
            let optional = u32::try_from(shape.optional).map_err(|_| CompileError::OutOfMemory)?;
            let (id, params) = (self.supply.fresh_lambda(), self.tree.list(params));
            let fun = self.tree.function(Function { id, params, optional, refused: 0, rest, body });
            self.tree.add(Node::Lambda(fun))
        };
        let pairs = Pairs::new(mc);
        let all: Vec<Value<'gc>> = shape.keywords.iter().map(|&(keyword, _)| keyword.value(mc)).collect();
        let required: Vec<Value<'gc>> = shape.keywords.iter().filter(|&&(_, required)| required).map(|&(keyword, _)| keyword.value(mc)).collect();
        let (all, required) = (Node::Quote(pairs.list(&all)?), Node::Quote(pairs.list(&required)?));
        let parts = [plain, self.read(core), self.tree.add(all), self.tree.add(required)];
        let parts = self.tree.list(parts);
        Ok(self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::MakeKeywordProcedure), parts)))
    }

    /// Builds a read of `place`.
    fn read(&mut self, place: Place) -> Id<'id> {
        let node = match place {
            Place::Local(var) => Node::Ref(var),
            Place::Slot { slot, checked } => {
                let op = if checked {
                    SlotOp::LoadChecked
                } else {
                    SlotOp::Load
                };
                Node::Intrinsic(Prim::Slot(op, slot), self.tree.list([]))
            }
        };
        self.tree.add(node)
    }

    /// Rebinds each keyword procedure of the `letrec` at `at`. The variable of its core is bound to the core, and the procedure's own
    /// variable to the keyword procedure around it.
    fn letrec(&mut self, at: Id<'id>) -> Result<(), CompileError> {
        let Node::Letrec(binds, body) = self.tree[at] else { return Ok(()) };
        self.at(at);
        let old: Vec<(Var, Id<'id>)> = self.tree[binds].to_vec();
        let mut made = Vec::with_capacity(old.len() + 1);
        for (var, init) in old {
            match self.keyword_procedures.get(&var).cloned() {
                Some((core, shape)) => {
                    made.push((core, init));
                    made.push((var, self.procedure(&shape, Place::Local(core))?));
                }
                None => made.push((var, init)),
            }
        }
        let binds = self.tree.list(made);
        self.tree.set(at, Node::Letrec(binds, body));
        Ok(())
    }

    /// Builds the definition of the keyword procedure in slot `procedure`, at the store `at`. `value` is the core procedure.
    ///
    /// The result stores the core in its own slot first. It then builds the keyword procedure around the core and stores it in `procedure`.
    fn define(&mut self, at: Id<'id>, value: Id<'id>, procedure: u32) -> Result<(), CompileError> {
        let Some((core, place, shape)) = self.unit.and_then(|unit| unit.keyword_definition(procedure)) else { return Ok(()) };
        self.at(at);
        let value = self.tree.list([value]);
        let set_core = self.tree.add(Node::Intrinsic(Prim::Slot(SlotOp::Store, core), value));
        let made = self.procedure(shape, place)?;
        let made = self.tree.list([made]);
        let set_procedure = self.tree.add(Node::Intrinsic(Prim::Slot(SlotOp::Store, procedure), made));
        let binds = self.tree.list([(self.supply.fresh_var(), set_core)]);
        self.tree.set(at, Node::Let(binds, set_procedure));
        Ok(())
    }

    /// Returns the keyword procedure that the callee of the call at `at` is known to be, if any. `callee` is what the call's listing
    /// says the callee names.
    fn known(&self, at: Id<'id>, callee: Option<Callee<'gc>>) -> Option<Direct<'gc>> {
        let (Node::App(function, _) | Node::KeywordApp(function, _)) = self.tree[at] else { return None };
        if let Node::Ref(var) = self.tree[function] {
            let (core, shape) = self.keyword_procedures.get(&var)?;
            return Some(Direct::Own(Place::Local(*core), shape.clone()));
        }
        match callee? {
            Callee::Variable(slot) => {
                let (core, shape) = self.unit?.keyword_core(slot)?;
                Some(Direct::Own(core, shape.clone()))
            }
            Callee::Import(import) => {
                let (core, shape) = CallShape::of_import(self.mc, import)?;
                Some(Direct::Import(core, shape))
            }
        }
    }

    /// Expands the call at `at`: a keyword call, or a plain call of a known keyword procedure. `callee` is what its listing says the
    /// callee names.
    ///
    /// Each value is first bound to a fresh variable, callee first and then the arguments in written order. This fixes the evaluation
    /// order, because the call itself may pass the arguments in a different order. A call that matches its known keyword procedure
    /// calls the core directly and does not evaluate the callee. Any other call is a `keyword-apply`.
    ///
    /// Returns the call of the core and the core, if the call now goes directly to the core of an imported procedure.
    fn keyword_call(&mut self, at: Id<'id>, callee: Option<Callee<'gc>>) -> Result<Option<(Id<'id>, Import<'gc>)>, CompileError> {
        let mc = self.mc;
        let (function, labeled): (Id<'id>, Vec<l0::Labeled<'id, 'gc>>) = match self.tree[at] {
            Node::App(function, args) => (function, self.tree[args].iter().map(|&value| l0::Labeled { keyword: None, value }).collect()),
            Node::KeywordApp(function, args) => (function, self.tree[args].to_vec()),
            _ => return Ok(None),
        };
        self.at(at);
        let mut given: Vec<Keyword<'gc>> = labeled.iter().filter_map(|arg| arg.keyword).collect();
        keyword::sort(mc, &mut given);
        let direct = self.known(at, callee).filter(|known| known.shape().matches(&given, labeled.len() - given.len()));
        let mut binds = Vec::with_capacity(labeled.len() + 1);
        let mut procedure = None;
        if direct.is_none() {
            let var = self.supply.fresh_var();
            binds.push((var, function));
            procedure = Some(var);
        }
        let (mut keyword_vars, mut positional) = (Vec::new(), Vec::new());
        for arg in labeled {
            let var = self.supply.fresh_var();
            binds.push((var, arg.value));
            match arg.keyword {
                Some(keyword) => keyword_vars.push((keyword, var)),
                None => positional.push(self.tree.add(Node::Ref(var))),
            }
        }
        let mut imported = None;
        let call = match (direct, procedure) {
            (Some(direct), _) => {
                let (call, core) = self.direct(direct, &keyword_vars, positional)?;
                imported = core.map(|core| (call, core));
                call
            }
            (None, procedure) => {
                let procedure = procedure.expect("an indirect call binds its procedure");
                let keywords: Vec<Value<'gc>> = given.iter().map(|keyword| keyword.value(mc)).collect();
                let mut values = self.tree.add(Node::Quote(Value::NULL));
                for keyword in given.iter().rev() {
                    let &(_, var) = keyword_vars.iter().find(|&&(given, _)| given == *keyword).expect("a keyword the call gives");
                    let pair = [self.tree.add(Node::Ref(var)), values];
                    let pair = self.tree.list(pair);
                    values = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), pair));
                }
                let keywords = Node::Quote(Pairs::new(mc).list(&keywords)?);
                let mut all = vec![self.tree.add(Node::Ref(procedure)), self.tree.add(keywords), values];
                all.extend(positional);
                all.push(self.tree.add(Node::Quote(Value::NULL)));
                let all = self.tree.list(all);
                self.tree.add(Node::Intrinsic(Prim::Request(Request::KeywordApply), all))
            }
        };
        if binds.is_empty() {
            self.replace(at, call);
            return Ok(imported.map(|(_, core)| (at, core)));
        }
        let binds = self.tree.list(binds);
        self.tree.set(at, Node::Let(binds, call));
        Ok(imported)
    }

    /// Builds a direct call of the core procedure of `direct`. Returns the call, and the core if it is an import.
    ///
    /// The core takes one argument per keyword of the procedure, in sorted order, followed by the positional arguments. `keyword_vars` maps each keyword that the call supplies to the variable holding its value. A keyword that the call does not supply is passed as the unsupplied value.
    fn direct(&mut self, direct: Direct<'gc>, keyword_vars: &[(Keyword<'gc>, Var)], positional: Vec<Id<'id>>) -> Result<(Id<'id>, Option<Import<'gc>>), CompileError> {
        let mut args = Vec::with_capacity(direct.shape().keywords.len() + positional.len());
        for &(keyword, _) in &direct.shape().keywords {
            let value = match keyword_vars.iter().find(|&&(given, _)| given == keyword) {
                Some(&(_, var)) => Node::Ref(var),
                None => Node::Quote(Value::UNSUPPLIED),
            };
            args.push(self.tree.add(value));
        }
        args.extend(positional);
        let (callee, core) = match direct {
            Direct::Own(core, _) => (self.read(core), None),
            Direct::Import(core, _) => {
                let node = import_node(self.mc, self.tree, core)?;
                (self.tree.add(node), Some(core))
            }
        };
        let args = self.tree.list(args);
        Ok((self.tree.add(Node::App(callee, args)), core))
    }

    /// Expands the `case-lambda` at `at` into one procedure.
    fn case(&mut self, at: Id<'id>) -> Result<(), CompileError> {
        let Node::Case(id, clauses) = self.tree[at] else { return Ok(()) };
        self.at(at);
        let lambdas: Vec<Id<'id>> = self.tree[clauses].to_vec();
        let mut funs = Vec::with_capacity(lambdas.len());
        for &lambda in &lambdas {
            let Node::Lambda(fun) = self.tree[lambda] else { return Ok(()) };
            funs.push(fun);
        }
        let shapes: Vec<(usize, bool)> = funs.iter().map(|&fun| (self.tree[self.tree[fun].params].len(), self.tree[fun].rest.is_some())).collect();
        let made = if is_wide(&shapes) {
            self.wide(id, &shapes, lambdas)?
        } else {
            // Each clause takes its rest parameter as an ordinary last parameter. The procedure builds the list and passes it.
            for &fun in &funs {
                let Function { params, rest, .. } = self.tree[fun];
                if let Some(rest) = rest {
                    let all: Vec<Var> = self.tree[params].iter().copied().chain([rest]).collect();
                    self.tree[fun].params = self.tree.list(all);
                    self.tree[fun].rest = None;
                }
            }
            self.dispatch(id, &shapes, lambdas)?
        };
        self.replace(at, made);
        Ok(())
    }

    /// Builds the procedure of a wide `case-lambda` from the lambdas of its clauses. `shapes` holds the number of parameters of each
    /// clause, and whether it has a rest parameter. A `case-lambda` is wide if its widest clause does not fit the parameter registers of
    /// a frame, so [`Params::dispatch`] cannot give the procedure a parameter for each of them.
    ///
    /// The procedure takes all its arguments as one list. It counts them, and applies the first clause that takes that number to the list. If no clause
    /// does, it raises the arity error itself, since the VM accepts any number for it.
    ///
    /// For `(case-lambda [(a) x] [(a b ... q) y] [(a b . more) z])`, where the second clause has 17 parameters, the result is:
    ///
    /// ```text
    /// (lambda args
    ///   (let ([c1 (lambda (a) x)] [c2 (lambda (a b ... q) y)] [c3 (lambda (a b . more) z)])
    ///     (let ([count (length args)])
    ///       (if (eq? count 1)
    ///           (apply c1 args)
    ///           (if (eq? count 17)
    ///               (apply c2 args)
    ///               (if (< count 2) (refuse-arity count) (apply c3 args)))))))
    /// ```
    fn wide(&mut self, id: u32, shapes: &[(usize, bool)], lambdas: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let (args, count) = (self.supply.fresh_var(), self.supply.fresh_var());
        let clauses: Vec<Var> = shapes.iter().map(|_| self.supply.fresh_var()).collect();
        let operands = [self.tree.add(Node::Ref(count))];
        let operands = self.tree.list(operands);
        let mut dispatch = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::RefuseArity), operands));
        for (&(fixed, rest), &var) in shapes.iter().zip(&clauses).rev() {
            let fixed = Value::fixnum(i64::try_from(fixed).map_err(|_| CompileError::OutOfMemory)?).ok_or(CompileError::OutOfMemory)?;
            let operands = [self.tree.add(Node::Ref(count)), self.tree.add(Node::Quote(fixed))];
            let operands = self.tree.list(operands);
            let passed = [self.tree.add(Node::Ref(var)), self.tree.add(Node::Ref(args))];
            let passed = self.tree.list(passed);
            let call = self.tree.add(Node::Intrinsic(Prim::Request(Request::Apply), passed));
            dispatch = if rest {
                // A clause with a rest parameter takes its own number of parameters or more.
                let fewer = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Lt), operands));
                self.tree.add(Node::If(fewer, dispatch, call))
            } else {
                let same = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
                self.tree.add(Node::If(same, call, dispatch))
            };
        }
        let operands = [self.tree.add(Node::Ref(args))];
        let operands = self.tree.list(operands);
        let length = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Length), operands));
        let binds = self.tree.list([(count, length)]);
        let counted = self.tree.add(Node::Let(binds, dispatch));
        let binds = self.tree.list(clauses.iter().copied().zip(lambdas));
        let body = self.tree.add(Node::Let(binds, counted));
        let params = self.tree.list(std::iter::empty());
        let fun = self.tree.function(Function { id, params, optional: 0, refused: 0, rest: Some(args), body });
        Ok(self.tree.add(Node::Lambda(fun)))
    }

    /// Builds the procedure of a `case-lambda` from the lambdas of its clauses. `shapes` holds the number of parameters of each clause,
    /// and whether it has a rest parameter.
    ///
    /// The procedure is one lambda. It has a parameter for each parameter of the widest clause. The ones past the narrowest clause are optional, and
    /// it has a rest parameter if any clause has one. So the VM binds the arguments as for any procedure, and it refuses the numbers of arguments
    /// that no clause takes. See `Shape::refused` in the VM.
    ///
    /// The body binds each clause's lambda to a variable. It then finds the number of arguments from the parameters that are unsupplied, and calls the
    /// first clause that takes that number. Each call is a tail call of a local lambda, which a later pass turns into a jump in the same frame.
    ///
    /// For `(case-lambda [(a) x] [(a b c) y] [(a . more) z])` the result is:
    ///
    /// ```text
    /// (lambda (p1 [p2] [p3] . rest)
    ///   (let ([c1 (lambda (a) x)] [c2 (lambda (a b c) y)] [c3 (lambda (a more) z)])
    ///     (if (eq? p2 #<unsupplied>)
    ///         (c1 p1)
    ///         (if (eq? p3 #<unsupplied>)
    ///             (c3 p1 (cons p2 '()))
    ///             (if (null? rest) (c2 p1 p2 p3) (c3 p1 (cons p2 (cons p3 rest))))))))
    /// ```
    fn dispatch(&mut self, id: u32, shapes: &[(usize, bool)], lambdas: Vec<Id<'id>>) -> Result<Id<'id>, CompileError> {
        let least = shapes.iter().map(|&(fixed, _)| fixed).min().unwrap_or(0);
        let most = shapes.iter().map(|&(fixed, _)| fixed).max().unwrap_or(0);
        let any_rest = shapes.iter().any(|&(_, rest)| rest);
        let params: Vec<Var> = (0..most).map(|_| self.supply.fresh_var()).collect();
        let rest = if any_rest {
            Some(self.supply.fresh_var())
        } else {
            None
        };
        let clauses: Vec<Var> = shapes.iter().map(|_| self.supply.fresh_var()).collect();
        let mut refused = 0u16;
        // The call for exactly `most` arguments, then the tests for the smaller numbers around it, from the largest down.
        let mut dispatch = self.arm(shapes, &clauses, &params, most, None);
        if let Some(rest) = rest {
            let more = self.arm(shapes, &clauses, &params, most + 1, Some(rest));
            let operands = [self.tree.add(Node::Ref(rest))];
            let operands = self.tree.list(operands);
            let none = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::IsNull), operands));
            dispatch = self.tree.add(Node::If(none, dispatch, more));
        }
        for count in (least..most).rev() {
            if count > least && chosen(shapes, count).is_none() {
                refused |= 1 << (count - least - 1);
            }
            let operands = [self.tree.add(Node::Ref(params[count])), self.tree.add(Node::Quote(Value::UNSUPPLIED))];
            let operands = self.tree.list(operands);
            let missing = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Eq), operands));
            let arm = self.arm(shapes, &clauses, &params, count, None);
            dispatch = self.tree.add(Node::If(missing, arm, dispatch));
        }
        let binds = self.tree.list(clauses.iter().copied().zip(lambdas));
        let body = self.tree.add(Node::Let(binds, dispatch));
        let optional = u32::try_from(most - least).map_err(|_| CompileError::TooManyOptional(id))?;
        let params = self.tree.list(params);
        let fun = self.tree.function(Function { id, params, optional, refused, rest, body });
        Ok(self.tree.add(Node::Lambda(fun)))
    }

    /// Builds the call of the clause that takes `count` arguments. `clauses` are the variables that hold the clauses' lambdas, and `params` are the
    /// parameters of the procedure. With `more`, the call is for any number above the widest clause, and `more` holds the arguments past `params`.
    ///
    /// A clause with a rest parameter gets the arguments past its own parameters as a list. If no clause takes `count` arguments, the VM refuses the
    /// call before this code runs, and the result is a constant.
    fn arm(&mut self, shapes: &[(usize, bool)], clauses: &[Var], params: &[Var], count: usize, more: Option<Var>) -> Id<'id> {
        let Some(index) = chosen(shapes, count) else { return self.tree.add(Node::Quote(Value::VOID)) };
        let (fixed, rest) = shapes[index];
        let given = count.min(params.len());
        let mut args: Vec<Id<'id>> = params[..fixed].iter().map(|&param| self.tree.add(Node::Ref(param))).collect();
        if rest {
            let mut list = match more {
                Some(more) => self.tree.add(Node::Ref(more)),
                None => self.tree.add(Node::Quote(Value::NULL)),
            };
            for &param in params[fixed..given].iter().rev() {
                let operands = [self.tree.add(Node::Ref(param)), list];
                let operands = self.tree.list(operands);
                list = self.tree.add(Node::Intrinsic(Prim::Intrinsic(Intrinsic::Cons), operands));
            }
            args.push(list);
        }
        let callee = self.tree.add(Node::Ref(clauses[index]));
        let args = self.tree.list(args);
        self.tree.add(Node::App(callee, args))
    }
}

/// Returns whether a `case-lambda` whose clauses have `shapes` is wide: its widest clause, with a rest parameter if any clause has one,
/// needs more parameter registers than a frame has.
fn is_wide(shapes: &[(usize, bool)]) -> bool {
    let most = shapes.iter().map(|&(fixed, _)| fixed).max().unwrap_or(0);
    let any_rest = shapes.iter().any(|&(_, rest)| rest);
    most + usize::from(any_rest) > usize::from(MAX_PARAMS)
}

/// Returns the index of the first clause that takes `count` arguments. `shapes` holds the number of parameters of each clause, and
/// whether it has a rest parameter.
fn chosen(shapes: &[(usize, bool)], count: usize) -> Option<usize> {
    shapes.iter().position(|&(fixed, rest)| fixed == count || (rest && fixed <= count))
}

/// Returns the keyword and optionality of each parameter in `formals`, in the order written.
fn described<'id, 'gc>(tree: &L0<'id, 'gc>, formals: l0::Span<'id, l0::Formal<'id, 'gc>>) -> Vec<keyword::Param<'gc>> {
    tree[formals].iter().map(|formal| keyword::Param { keyword: formal.keyword, optional: formal.default.is_some() }).collect()
}
