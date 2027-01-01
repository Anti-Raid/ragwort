//! The expander. It translates Scheme syntax into the compiler's core forms. Hygiene uses sets of scopes,
//! as in Racket. A binding form adds a fresh scope to the identifiers it binds and to its body.
//! Each macro step flips a fresh scope on its input and on its output. The flip distinguishes the syntax that the macro introduces
//! from the syntax that it was given. An identifier refers to the binding of its name whose
//! scope set is the largest subset of the identifier's own scope set.

use std::collections::HashSet;
use std::ops::{Deref, DerefMut};

use ragwort_compiler::front::module::{self, ModuleBuilder, Resolver, SpecError};
use ragwort_compiler::front::steps::Step;
use ragwort_compiler::front::table_types::Declared;
use ragwort_compiler::Compiler;
use ragwort_compiler::front::{Core, Lambda, Place, Position, Prim, Var};
use crate::expander::{CoreForm, Engine, Expand, Forms, Host};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::string::Strings;
use ragwort_common_types::symbol::{Symbol, Symbols};
use ragwort_common_core::PrinterDef;
use ragwort_common_core::objects::{Module, ModuleFields};
use ragwort_common_intrinsics::Intrinsic;

use crate::core_data::Written;
use crate::properties::Property;
use crate::scope::{Op, Scope};
use crate::tree::{Stx, View};
use crate::{ExpandError, ExpandErrorKind};

/// The tag of Scheme's macros. See [`ragwort_compiler::front::module::Export::transformer`].
pub const LANGUAGE: u8 = 1;

/// The forms that the expander handles directly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    Quote,
    If,
    Lambda,
    CaseLambda,
    /// A table of keys and values, which the reader writes for `{key value ...}`.
    Table,
    /// A string joined from parts, which the reader writes for `#~"text {part}"`.
    Interpolate,
    /// `rg/intr`, `rg/host` and their `/apply` forms: the core forms that call primitives and host functions. See
    /// [`CoreForm::Intrinsic`] and the forms after it.
    Primitive(CoreForm),
    Define,
    Set,
    Begin,
    Let,
    Letrec,
    Require,
    Provide,
    DefineSyntax,
    /// `(define-for-syntax name value)`: defines a variable for code that runs during expansion. See [`Expander::for_syntax`].
    DefineForSyntax,
    /// `(begin-for-syntax form ...)`: runs the forms during expansion. A `define` among them is a `define-for-syntax`.
    BeginForSyntax,
    LetSyntax,
    LetrecSyntax,
    SyntaxCase,
    WithSyntax,
    Syntax,
    /// `(quote-syntax datum)`: returns `datum` as a syntax object, unchanged. A pattern variable in `datum` is not replaced by its match.
    QuoteSyntax,
    /// `define-table-type` and `struct`: see [`crate::table_types`].
    TableType,
    /// `enum`: see [`crate::table_types`].
    Enum,
}

/// The built-in macros, which are written in Rust.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Macro {
    LetStar,
    LetValues,
    LetStarValues,
    DefineValues,
    And,
    Or,
    When,
    Unless,
    Cond,
    Case,
    /// `cond-expand` and `rg/features`. See [`crate::cond_expand`].
    CondExpand,
    Features,
    Do,
    Quasiquote,
    Guard,
    WithMark,
    /// `let/cc` and `let/ec`, which give `call/cc` and `call/ec` a body. See [`crate::derived`].
    LetCc,
    LetEc,
    /// `rg/block`, `rg/loop`, `rg/break` and `rg/continue`, which are the core forms `block`, `loop`, `break` and `continue`. See
    /// [`crate::derived`].
    Block,
    Loop,
    Break,
    Continue,
    /// `rg/receive`, which is the core form `receive`. See [`crate::derived`].
    Receive,
    /// `rg/guard`, which is the core form `guard`, or `guard/no-traceback` with `#:no-traceback`. See [`crate::derived`].
    RgGuard,
    /// `rg/danger` and `rg/unsafe`, which are the core forms `danger` and `unsafe`. See [`crate::derived`].
    Danger,
    Unsafe,
    /// `rg/switch`, which is the core form `switch`. See [`crate::derived`].
    RgSwitch,
    SyntaxRules,
    /// `(define-syntax-rule (name part ...) template)`: defines a macro with one rule.
    DefineSyntaxRule,
    WithSyntax,
    /// `(quasisyntax template)`, which the reader writes for `` #`template ``. See `Expander::quasisyntax`.
    Quasisyntax,
    Match,
    StructCopy,
    /// A named `let`. No keyword is bound to this macro. The `let` form expands to it when its first argument is an identifier.
    NamedLet,
}

/// Auxiliary keywords, which have a meaning only inside other forms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Aux {
    Else,
    Arrow,
    Unquote,
    UnquoteSplicing,
    /// `unsyntax` and `unsyntax-splicing`, which mark the expressions inside a `quasisyntax` template.
    Unsyntax,
    UnsyntaxSplicing,
    Underscore,
    Ellipsis,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Keyword {
    Form(Form),
    Macro(Macro),
    Aux(Aux),
}

/// The units of work that binding one required name counts as. See [`Mutation::spend_work`].
const NAME_WORK: u64 = 4096;

const KEYWORDS: [(&str, Keyword); 70] = [
    ("define-table-type", Keyword::Form(Form::TableType)),
    ("struct", Keyword::Form(Form::TableType)),
    ("enum", Keyword::Form(Form::Enum)),
    ("struct-copy", Keyword::Macro(Macro::StructCopy)),
    ("quote", Keyword::Form(Form::Quote)),
    ("if", Keyword::Form(Form::If)),
    ("lambda", Keyword::Form(Form::Lambda)),
    ("case-lambda", Keyword::Form(Form::CaseLambda)),
    ("rg/table", Keyword::Form(Form::Table)),
    ("rg/intr", Keyword::Form(Form::Primitive(CoreForm::Intrinsic))),
    ("rg/intr/apply", Keyword::Form(Form::Primitive(CoreForm::ApplyIntrinsic))),
    ("rg/host", Keyword::Form(Form::Primitive(CoreForm::Host))),
    ("rg/host/apply", Keyword::Form(Form::Primitive(CoreForm::ApplyHost))),
    ("rg/interpolate", Keyword::Form(Form::Interpolate)),
    ("define", Keyword::Form(Form::Define)),
    ("set!", Keyword::Form(Form::Set)),
    ("begin", Keyword::Form(Form::Begin)),
    ("let", Keyword::Form(Form::Let)),
    ("letrec", Keyword::Form(Form::Letrec)),
    ("letrec*", Keyword::Form(Form::Letrec)),
    ("require", Keyword::Form(Form::Require)),
    ("provide", Keyword::Form(Form::Provide)),
    ("define-syntax", Keyword::Form(Form::DefineSyntax)),
    ("define-for-syntax", Keyword::Form(Form::DefineForSyntax)),
    ("begin-for-syntax", Keyword::Form(Form::BeginForSyntax)),
    ("let-syntax", Keyword::Form(Form::LetSyntax)),
    ("letrec-syntax", Keyword::Form(Form::LetrecSyntax)),
    ("syntax-case", Keyword::Form(Form::SyntaxCase)),
    ("syntax", Keyword::Form(Form::Syntax)),
    ("quote-syntax", Keyword::Form(Form::QuoteSyntax)),
    ("quasisyntax", Keyword::Macro(Macro::Quasisyntax)),
    ("unsyntax", Keyword::Aux(Aux::Unsyntax)),
    ("unsyntax-splicing", Keyword::Aux(Aux::UnsyntaxSplicing)),
    ("syntax-rules", Keyword::Macro(Macro::SyntaxRules)),
    ("define-syntax-rule", Keyword::Macro(Macro::DefineSyntaxRule)),
    ("match", Keyword::Macro(Macro::Match)),
    ("with-syntax", Keyword::Form(Form::WithSyntax)),
    ("let*", Keyword::Macro(Macro::LetStar)),
    ("let-values", Keyword::Macro(Macro::LetValues)),
    ("let*-values", Keyword::Macro(Macro::LetStarValues)),
    ("define-values", Keyword::Macro(Macro::DefineValues)),
    ("and", Keyword::Macro(Macro::And)),
    ("or", Keyword::Macro(Macro::Or)),
    ("when", Keyword::Macro(Macro::When)),
    ("unless", Keyword::Macro(Macro::Unless)),
    ("cond", Keyword::Macro(Macro::Cond)),
    ("case", Keyword::Macro(Macro::Case)),
    ("cond-expand", Keyword::Macro(Macro::CondExpand)),
    ("rg/features", Keyword::Macro(Macro::Features)),
    ("do", Keyword::Macro(Macro::Do)),
    ("quasiquote", Keyword::Macro(Macro::Quasiquote)),
    ("guard", Keyword::Macro(Macro::Guard)),
    ("with-continuation-mark", Keyword::Macro(Macro::WithMark)),
    ("let/cc", Keyword::Macro(Macro::LetCc)),
    ("let/ec", Keyword::Macro(Macro::LetEc)),
    ("rg/block", Keyword::Macro(Macro::Block)),
    ("rg/loop", Keyword::Macro(Macro::Loop)),
    ("rg/break", Keyword::Macro(Macro::Break)),
    ("rg/continue", Keyword::Macro(Macro::Continue)),
    ("rg/receive", Keyword::Macro(Macro::Receive)),
    ("rg/guard", Keyword::Macro(Macro::RgGuard)),
    ("rg/danger", Keyword::Macro(Macro::Danger)),
    ("rg/unsafe", Keyword::Macro(Macro::Unsafe)),
    ("rg/switch", Keyword::Macro(Macro::RgSwitch)),
    ("else", Keyword::Aux(Aux::Else)),
    ("=>", Keyword::Aux(Aux::Arrow)),
    ("unquote", Keyword::Aux(Aux::Unquote)),
    ("unquote-splicing", Keyword::Aux(Aux::UnquoteSplicing)),
    ("_", Keyword::Aux(Aux::Underscore)),
    ("...", Keyword::Aux(Aux::Ellipsis)),
];

/// What an identifier refers to, with this language's keywords.
pub(crate) type Binding<'gc> = crate::expander::Binding<'gc, Keyword>;

/// An item of a body: a variable definition or an expression. The items keep their source order.
enum Item {
    /// A definition: the variable and the expression for its value.
    Define(Var, Stx),
    Expr(Stx),
}

/// What is left to scan in a body or a module.
enum Queued {
    Form(Stx),
    /// The end of the forms that the last properties are on, as many as the number says.
    EndProperties(usize),
}

impl Queued {
    fn all(forms: Vec<Stx>) -> impl Iterator<Item = Self> {
        forms.into_iter().rev().map(Self::Form)
    }
}

/// The state of scanning a body. `stx` is the form that owns the body. `queue` holds the forms still to scan, in reverse order. `items` holds the definitions and expressions found so far. `defined` holds the identifiers of the variables defined. `names` holds those and the identifiers of the macros defined.
struct Scan<'gc> {
    stx: Stx,
    queue: Vec<Queued>,
    /// The properties around the form that is scanned.
    properties: Vec<Property<'gc>>,
    items: Vec<Item>,
    defined: Vec<Stx>,
    names: Vec<Stx>,
}

/// The next step of expanding an expression. See [`steps`]. Each call produces a [`Core`] form.
/// Returns the items of a form after its head. The vector is reused.
fn after_head(mut items: Vec<Stx>) -> Vec<Stx> {
    items.remove(0);
    items
}

pub(crate) type Ex<'a, 'gc> = crate::expander::Ex<'a, 'gc, Expander<'a, 'gc>>;

/// A call that the step driver runs for the expander.
pub(crate) type Call<'a, 'gc> = crate::expander::Call<'a, 'gc, Expander<'a, 'gc>>;

/// A form at the top level or in a body, classified by [`Expander::head`] after the macro uses at its head are expanded.
enum Head {
    Define(Stx),
    DefineSyntax(Stx),
    DefineForSyntax(Stx),
    BeginForSyntax(Vec<Stx>),
    Require(Stx),
    Provide(Stx),
    Begin(Vec<Stx>),
    TableType(Stx),
    Enum(Stx),
    /// A definition, or a `begin`, with its properties.
    Marked(Vec<Stx>, Box<Head>),
    Expr(Stx),
}

/// What is left to do of a `provide` form.
enum Provide<'gc> {
    Spec(Stx),
    /// Keeps the properties with these keys on the exports from this number on.
    Properties(usize, Vec<Value<'gc>>),
}

/// What [`Expander::head`] finds around a form.
enum Around {
    /// A property on the form, or on one that a macro made it of.
    Property(Stx),
    /// The name of a macro that made the form.
    Macro(Stx),
}

/// A declared top-level form of a module's Scheme source. Its definitions are already bound. Pass it to [`Expander::lower`].
pub struct Top<'gc>(TopForm<'gc>);

impl Top<'_> {
    /// Returns whether the form is a `define-table-type` or an `enum`.
    pub(crate) fn defines_types(&self) -> bool {
        matches!(self.0, TopForm::TableType(..))
    }
}

enum TopForm<'gc> {
    /// A definition: the slot of the module variable and the expression for its value.
    Define(u32, Stx),
    /// A `define-table-type` or `enum` form and its `#:meta` expression. See [`Expander::lower_type`].
    TableType(Declared<'gc>, Option<Stx>),
    Expr(Stx),
}

/// Expands the Scheme files of a module into a [`ModuleBuilder`], which other front ends can also add to.
/// First call [`Expander::declare`] on each form of the files. Then call [`Expander::provide`] and start
/// the module. Then call [`Expander::lower`] on each [`Top`], in order. Finally call [`Expander::finish`].
pub struct Expander<'a, 'gc> {
    /// The state that every front end has: the syntax tree, the bindings and the macros. See [`Engine`]. Its `module` is the builder
    /// of the module being expanded.
    pub(crate) engine: Engine<'a, 'gc, Keyword>,
    /// The `provide` forms declared so far. [`Expander::provide`] processes them after every form is declared, so they can name a definition anywhere in the module.
    provides: Vec<Stx>,
    /// The index of the top-level form being expanded.
    pub(crate) form: u32,
    /// The slot of the module variable that the form defines, if the form defines it as a `lambda`.
    pub(crate) defining: Option<u32>,
    /// The local variables bound to the name of a value's kind, as by `(let ((kind (type-of x))) ...)`. See [`Expander::names_kind`].
    kinds: HashSet<Var>,
    /// What the source says about the module and its core forms do not. See [`crate::core_data`].
    pub(crate) written: Written<'gc>,
    /// The properties around the top-level form that is being declared.
    properties: Vec<Property<'gc>>,
    /// The names that the module requires only `for-syntax`, as the bits of their symbols. Run-time code can't use them.
    for_syntax: HashSet<u64>,
    /// The names that [`Expander::check_kind_names`] looks for.
    kind_names: KindNames,
    /// Finds the modules that `require` and the `library` requirement of `cond-expand` name.
    resolver: &'a mut dyn Resolver<'gc>,
}

/// The names of the prelude that a comparison with the name of a kind is written with.
///
/// Each is kept as a [`Named`], not as a symbol. So a module that names none of them adds no symbol to its arena.
struct KindNames {
    /// The names of the modules scheme/core and scheme/list, which define them.
    modules: [Named; 2],
    type_of: Named,
    /// `eq?`, `eqv?` and `equal?`, which compare with one name.
    compares: [Named; 3],
    /// `memq`, `memv` and `member`, which look in a list of names.
    members: [Named; 3],
}

/// A name, with the hash that the arena's symbol of that name has.
#[derive(Clone, Copy)]
struct Named {
    hash: u64,
    text: &'static str,
}

impl Named {
    fn new<'gc>(mc: &Mutation<'gc>, symbols: Symbols<'gc>, text: &'static str) -> Self {
        Self { hash: symbols.hash_of_str(mc, text), text }
    }

    /// Returns whether `symbol` has this name. The hash settles nearly every case, and the text is compared only if it matches.
    fn is<'gc>(self, mc: &Mutation<'gc>, symbol: Symbol<'gc>) -> bool {
        symbol.hash(mc) == self.hash && ragwort_common_types::string::chars(&Strings::new(mc), symbol.name(mc)).eq(self.text.chars())
    }
}

impl<'a, 'gc> Deref for Expander<'a, 'gc> {
    type Target = Engine<'a, 'gc, Keyword>;

    fn deref(&self) -> &Self::Target {
        &self.engine
    }
}

impl DerefMut for Expander<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.engine
    }
}

impl<'a, 'gc> Host<'a, 'gc> for Expander<'a, 'gc> {
    type Keyword = Keyword;

    fn expand(&mut self, stx: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        Expander::expand(self, stx)
    }

    fn assign(&mut self, id: Stx, value: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        self.set(id, value)
    }
}

impl<'a, 'gc> Expander<'a, 'gc> {
    /// Creates an expander for the Scheme files of the module named `name`. `printer` writes the values in the module's interpolated strings. The module implicitly requires each module of `implicit` in order, which must have run. An export of a later
    /// module shadows the same name from an earlier one. Without implicit modules, the module starts with Scheme's forms and no procedure.
    /// `resolver` finds the modules that the files require. `compiler` compiles the module's forms and runs its transformers.
    pub fn new(
        mc: &'a Mutation<'gc>,
        symbols: Symbols<'gc>,
        name: &str,
        printer: Option<&'static PrinterDef>,
        implicit: &[Gc<'gc, Module>],
        resolver: &'a mut dyn Resolver<'gc>,
        compiler: &'a Compiler<'a>,
    ) -> Result<Self, ExpandError> {
        let strings = Strings::new(mc);
        let mut builder = ModuleBuilder::new(mc, symbols.intern_str(&strings, name)?, compiler);
        builder.set_printer(printer);
        for &module in implicit {
            builder.require_implicitly(mc, symbols, module).map_err(|_| OutOfMemory)?;
        }
        let (ellipsis, underscore) = (Keyword::Aux(Aux::Ellipsis), Keyword::Aux(Aux::Underscore));
        let engine = Engine::new(mc, symbols, builder, &KEYWORDS, Some(ellipsis), Some(underscore), None, LANGUAGE)?;
        let kind_names = KindNames {
            modules: [Named::new(mc, symbols, "scheme/core"), Named::new(mc, symbols, "scheme/list")],
            type_of: Named::new(mc, symbols, "type-of"),
            compares: [Named::new(mc, symbols, "eq?"), Named::new(mc, symbols, "eqv?"), Named::new(mc, symbols, "equal?")],
            members: [Named::new(mc, symbols, "memq"), Named::new(mc, symbols, "memv"), Named::new(mc, symbols, "member")],
        };
        Ok(Self { engine, provides: Vec::new(), form: 0, defining: None, kinds: HashSet::new(), written: Written::default(), properties: Vec::new(), for_syntax: HashSet::new(), kind_names, resolver })
    }

    /// Gives no template to the procedures that only their own definitions name. See [`ModuleBuilder::skip_unnamed_templates`]. Call
    /// after [`Expander::provide`], with every form of the module read.
    pub fn skip_unnamed_templates(&mut self) {
        let engine = &mut self.engine;
        engine.module.skip_unnamed_templates(engine.tree.names());
    }

    /// Returns the module's builder, which other front ends use to add to the same module.
    pub fn builder(&mut self) -> &mut ModuleBuilder<'a, 'gc> {
        &mut self.engine.module
    }

    /// Declares `node`, a form from the reader. Binds its definitions, resolves its `require`s, and records its `provide`s.
    /// Appends the definitions and expressions it holds to `out`. `first` is the index, among the module's top-level forms, of the form at `out[0]`.
    pub fn declare(&mut self, node: Stx, first: u32, out: &mut Vec<Top<'gc>>) -> Result<(), ExpandError> {
        let mut queue = vec![Queued::Form(self.top(node)?)];
        while let Some(next) = queue.pop() {
            let form = match next {
                Queued::Form(form) => form,
                Queued::EndProperties(count) => {
                    self.properties.truncate(self.properties.len() - count);
                    continue;
                }
            };
            let head = match self.head(form)? {
                Head::Marked(properties, head) => {
                    queue.push(Queued::EndProperties(properties.len()));
                    for property in properties {
                        let property = self.read_property(property)?;
                        self.properties.push(property);
                    }
                    *head
                }
                head => head,
            };
            match head {
                Head::Define(form) => {
                    let (id, value) = self.definition(form)?;
                    let index = u32::try_from(out.len()).ok().and_then(|count| first.checked_add(count)).ok_or_else(|| self.error(OutOfMemory, form))?;
                    let slot = self.define_top(id, index)?;
                    // `define-values` assigns the variable in the next form, which has this index since the definition itself is none.
                    if matches!(self.engine.tree.view(value)?, View::Datum(Value::UNDEFINED)) {
                        self.engine.module.define_by_set(slot);
                    } else {
                        out.push(Top(TopForm::Define(slot, value)));
                    }
                }
                Head::DefineSyntax(form) => {
                    let (id, macro_index) = self.define_syntax_now(form)?;
                    let index = u32::try_from(out.len()).ok().and_then(|count| first.checked_add(count)).ok_or_else(|| self.error(OutOfMemory, form))?;
                    self.bind_macro(id, macro_index, index)?;
                }
                Head::DefineForSyntax(form) => {
                    let index = u32::try_from(out.len()).ok().and_then(|count| first.checked_add(count)).ok_or_else(|| self.error(OutOfMemory, form))?;
                    self.for_syntax(vec![form], index)?;
                }
                Head::BeginForSyntax(forms) => {
                    let index = u32::try_from(out.len()).ok().and_then(|count| first.checked_add(count)).ok_or_else(|| self.error(OutOfMemory, node))?;
                    self.for_syntax(forms, index)?;
                }
                Head::Require(form) => {
                    for spec in self.proper(form)?.into_iter().skip(1) {
                        match self.for_syntax_specs(spec)? {
                            Some(specs) => {
                                for spec in specs {
                                    self.require(spec, true)?;
                                }
                            }
                            None => self.require(spec, false)?,
                        }
                    }
                }
                Head::Provide(form) => self.provides.push(form),
                Head::Begin(forms) => queue.extend(Queued::all(forms)),
                // The properties are taken off above.
                Head::Marked(..) => return Err(self.error(ExpandErrorKind::BadSyntax, form)),
                Head::TableType(form) => {
                    let index = self.next_index(out.len(), first, form)?;
                    let (declared, meta) = self.declare_type(form, index)?;
                    out.push(Top(TopForm::TableType(declared, meta)));
                }
                Head::Enum(form) => {
                    let index = self.next_index(out.len(), first, form)?;
                    let (declared, meta) = self.declare_enum(form, index)?;
                    out.push(Top(TopForm::TableType(declared, meta)));
                }
                Head::Expr(expr) => out.push(Top(TopForm::Expr(expr))),
            }
        }
        self.engine.forget_syntax();
        Ok(())
    }

    /// Runs `forms` during expansion: the forms of a `begin-for-syntax`, or one `define-for-syntax` form. A definition among them
    /// defines a compile-time variable, which only a macro transformer and other compile-time code can use. Every name is bound
    /// before any form runs, so the definitions can refer to each other. Then the forms run in order.
    ///
    /// ```text
    /// (define-for-syntax (twice items) (map (lambda (item) (* 2 item)) items))
    /// (define-syntax doubled
    ///   (lambda (stx) (syntax-case stx () [(_ n ...) (datum->syntax stx (cons 'list (twice (syntax->datum #'(n ...)))))])))
    /// ```
    ///
    /// The module keeps a compile-time variable that the code names. So the module's other files can use it, and a module that
    /// requires it gets it as a compile-time variable. `index` is the index of the top-level form that holds `forms`.
    fn for_syntax(&mut self, forms: Vec<Stx>, index: u32) -> Result<(), ExpandError> {
        let mut queue = forms;
        queue.reverse();
        let mut items = Vec::new();
        while let Some(form) = queue.pop() {
            match self.head(form)? {
                Head::Define(form) | Head::DefineForSyntax(form) => {
                    let (id, value) = self.definition(form)?;
                    items.push((Some(self.compile_time_variable(id, index)?), value, form));
                }
                Head::Begin(forms) | Head::BeginForSyntax(forms) => queue.extend(forms.into_iter().rev()),
                Head::Expr(expr) => items.push((None, expr, expr)),
                Head::DefineSyntax(form) | Head::Require(form) | Head::Provide(form) | Head::TableType(form) | Head::Enum(form) => return Err(self.error(ExpandErrorKind::Definition, form)),
                Head::Marked(..) => return Err(self.error(ExpandErrorKind::Definition, form)),
            }
        }
        for (variable, expr, form) in items {
            self.run_now(expr, form, variable)?;
        }
        Ok(())
    }

    /// Returns the specs of `spec`, if it is `(for-syntax spec ...)`.
    fn for_syntax_specs(&mut self, spec: Stx) -> Result<Option<Vec<Stx>>, ExpandError> {
        let Some(head) = self.engine.tree.first(spec)? else { return Ok(None) };
        if !self.is_id(head) || self.text(head).as_deref() != Some("for-syntax") {
            return Ok(None);
        }
        Ok(Some(after_head(self.proper(spec)?)))
    }

    /// Requires what `spec` names. A module is loaded once, and code of every phase sees it. So `for_syntax` only restricts the
    /// names: run-time code that uses one is an error, unless the module also requires the name without `for-syntax`.
    fn require(&mut self, spec: Stx, for_syntax: bool) -> Result<(), ExpandError> {
        let parsed = self.require_spec(spec)?;
        let parts = parsed.imports(self.engine.mc, self.resolver, self.engine.module.name()).map_err(|error| match error {
            SpecError::Resolve(at) => self.error(ExpandErrorKind::Resolve, at),
            SpecError::NotProvided(at) => self.error(ExpandErrorKind::NotProvided, at),
        })?;
        for (module, imports) in parts {
            // Each require binds every name again, so a file of many requires would otherwise cost far more than its size.
            let work = (imports.0.len() as u64).saturating_mul(NAME_WORK);
            if self.engine.mc.spend_work(work).is_err() {
                return Err(self.error(ragwort_common_types::Error::OutOfWork, spec));
            }
            if for_syntax || !self.for_syntax.is_empty() {
                for (name, import) in &imports.0 {
                    let key = self.engine.symbol(name)?.value(self.engine.mc);
                    if !for_syntax {
                        self.for_syntax.remove(&key.to_bits());
                        continue;
                    }
                    let plain = matches!(self.engine.module.binding(key), Some(module::Binding::Import(bound)) if bound == *import);
                    if !plain {
                        self.for_syntax.insert(key.to_bits());
                    }
                }
            }
            self.engine.module.require(self.engine.mc, self.engine.symbols, &module, imports).map_err(|error| self.module_error(error, spec))?;
        }
        Ok(())
    }

    /// Returns whether [`Expander::require`] would find the module `name`.
    pub(crate) fn finds_module(&mut self, name: &str) -> bool {
        self.resolver.resolve(self.engine.mc, name, self.engine.module.name()).is_some()
    }

    /// Fails with `ForSyntax` if `id` names an import that the module requires only `for-syntax`, and the code runs at run time.
    fn check_phase(&mut self, id: Stx) -> Result<(), ExpandError> {
        if self.for_syntax.is_empty() || self.engine.compile_time {
            return Ok(());
        }
        let Some(symbol) = self.engine.tree.symbol(id) else { return Ok(()) };
        if self.for_syntax.contains(&symbol.value(self.engine.mc).to_bits()) && self.engine.names_import(id)? {
            return Err(self.error(ExpandErrorKind::ForSyntax, id));
        }
        Ok(())
    }

    /// Exports the names of the module's `provide` forms. Call it after every form is declared.
    ///
    /// `(except-out spec name ...)` exports what `spec` exports, except the names. Each name must be one that `spec` exports. A nested
    /// `except-out` adds its names to the outer one's.
    ///
    /// A definition whose name starts with `%` is private. `all-defined-out` and `all-var-defined-out` leave it out, but the module can
    /// export it by name.
    pub fn provide(&mut self) -> Result<(), ExpandError> {
        for form in std::mem::take(&mut self.provides) {
            let mut specs = after_head(self.proper(form)?);
            specs.reverse();
            // The specs of a `properties-out` come before a mark, which has the keys and the number of the first export of the specs.
            let mut queue: Vec<Provide> = specs.into_iter().map(Provide::Spec).collect();
            while let Some(next) = queue.pop() {
                match next {
                    Provide::Spec(spec) => match self.properties_out(spec)? {
                        Some((keys, specs)) => {
                            queue.push(Provide::Properties(self.engine.module.provided().count(), keys));
                            queue.extend(specs.into_iter().rev().map(Provide::Spec));
                        }
                        None => self.provide_one(spec)?,
                    },
                    Provide::Properties(first, keys) => self.engine.module.keep_properties(first, &keys),
                }
            }
        }
        Ok(())
    }

    /// Returns the keys and the specs of `spec`, if it is `(properties-out (key ...) spec ...)`. It exports what its specs export, and asks to keep the properties with these keys on that for other
    /// modules.
    #[allow(clippy::type_complexity)]
    fn properties_out(&mut self, spec: Stx) -> Result<Option<(Vec<Value<'gc>>, Vec<Stx>)>, ExpandError> {
        let Some(head) = self.engine.tree.first(spec)?.filter(|&head| self.is_id(head)) else { return Ok(None) };
        if self.text(head).as_deref() != Some("properties-out") {
            return Ok(None);
        }
        let items = self.proper(spec)?;
        let [_, listed, specs @ ..] = items.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, spec)) };
        let mut keys = Vec::new();
        for key in self.proper(*listed)? {
            let Some(symbol) = self.engine.tree.symbol(key) else { return Err(self.error(ExpandErrorKind::BadSyntax, key)) };
            keys.push(symbol.value(self.engine.mc));
        }
        if keys.is_empty() || specs.is_empty() {
            return Err(self.error(ExpandErrorKind::BadSyntax, spec));
        }
        Ok(Some((keys, specs.to_vec())))
    }

    /// Exports the names of one spec of a `provide` form that is no `properties-out`.
    fn provide_one(&mut self, mut spec: Stx) -> Result<(), ExpandError> {
        let mut excepted = Vec::new();
        while let Some((inner, names)) = self.except_out(spec)? {
            excepted.extend(names);
            spec = inner;
        }
        if excepted.is_empty() {
            return self.provide_spec(spec);
        }
        let mut names = Vec::with_capacity(excepted.len());
        for &name in &excepted {
            names.push(self.text(name).expect("an identifier"));
        }
        self.engine.module.except(names);
        let provided = self.provide_spec(spec);
        let missed = self.engine.module.end_except();
        provided?;
        if let Some(index) = missed {
            return Err(self.error(ExpandErrorKind::NotProvided, excepted[index]));
        }
        Ok(())
    }

    /// Returns the spec and the names of `spec`, if it is `(except-out spec name ...)`.
    fn except_out(&mut self, spec: Stx) -> Result<Option<(Stx, Vec<Stx>)>, ExpandError> {
        if self.is_id(spec) {
            return Ok(None);
        }
        let items = self.proper(spec)?;
        let Some((&head, rest)) = items.split_first() else { return Ok(None) };
        if !self.is_id(head) || self.text(head).as_deref() != Some("except-out") {
            return Ok(None);
        }
        let Some((&inner, names)) = rest.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, spec)) };
        if names.is_empty() {
            return Err(self.error(ExpandErrorKind::BadSyntax, spec));
        }
        if let Some(&name) = names.iter().find(|&&name| !self.is_id(name)) {
            return Err(self.error(ExpandErrorKind::BadSyntax, name));
        }
        Ok(Some((inner, names.to_vec())))
    }

    /// Exports the names of one spec of a `provide` form.
    fn provide_spec(&mut self, spec: Stx) -> Result<(), ExpandError> {
        if self.is_id(spec) {
            let symbol = self.engine.tree.symbol(spec).expect("an identifier");
            let name = self.text(spec).expect("an identifier");
            self.engine.module.provide(&name, symbol.value(self.engine.mc)).map_err(|error| self.module_error(error, spec))?;
            return Ok(());
        }
        let items = self.proper(spec)?;
        let Some((&head, args)) = items.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, spec)) };
        let word = if self.is_id(head) {
            self.text(head)
        } else {
            None
        };
        match (word.as_deref(), args) {
            (Some("all-defined-out"), []) => self.engine.module.provide_all(self.engine.mc).map_err(|error| self.module_error(error, spec))?,
            // A compile-time variable is provided by its name, as any definition is. This form says so, as in Racket.
            (Some("for-syntax"), names) => {
                for &name in names {
                    if !self.is_id(name) {
                        return Err(self.error(ExpandErrorKind::BadSyntax, name));
                    }
                    let symbol = self.engine.tree.symbol(name).expect("an identifier");
                    let external = self.text(name).expect("an identifier");
                    self.engine.module.provide(&external, symbol.value(self.engine.mc)).map_err(|error| self.module_error(error, name))?;
                }
            }
            (Some("all-var-defined-out"), []) => self.engine.module.provide_all_variables(self.engine.mc).map_err(|error| self.module_error(error, spec))?,
            (Some("all-from-out"), modules) => {
                for &module in modules {
                    let Some(name) = self.text(module) else { return Err(self.error(ExpandErrorKind::BadSyntax, module)) };
                    self.engine.module.provide_all_from(self.engine.mc, self.engine.symbols, &name).map_err(|error| self.module_error(error, module))?;
                }
            }
            (Some("table-type-out"), &[name]) if self.is_id(name) => {
                let Binding::Slot(constructor) = self.resolve(name)? else { return Err(self.error(ExpandErrorKind::NotDefined, name)) };
                self.engine.module.provide_type(self.engine.mc, constructor).map_err(|error| self.module_error(error, name))?;
            }
            (Some("rename-out"), renames) => {
                for &rename in renames {
                    let (inner, external) = self.pair_of_names(rename)?;
                    let symbol = self.engine.tree.symbol(inner).expect("an identifier");
                    self.engine.module.provide(&external, symbol.value(self.engine.mc)).map_err(|error| self.module_error(error, rename))?;
                }
            }
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, spec)),
        }

        Ok(())
    }

    /// Parses `stx` as `(old new)`, a list of two identifiers. Returns the identifier `old` and the name of `new`.
    fn pair_of_names(&mut self, stx: Stx) -> Result<(Stx, String), ExpandError> {
        match *self.proper(stx)?.as_slice() {
            [old, new] if self.is_id(old) && self.is_id(new) => Ok((old, self.text(new).expect("an identifier"))),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Expands `top`, the module's top-level form with index `form`. The module must have been started.
    pub fn lower(&mut self, top: Top<'gc>, form: u32) -> Result<module::Form<'gc>, ExpandError> {
        self.form = form;
        let mark = self.engine.mark();
        let lowered = self.lower_top(top);
        self.engine.roll_back(&mark);
        lowered
    }

    fn lower_top(&mut self, top: Top<'gc>) -> Result<module::Form<'gc>, ExpandError> {
        match top.0 {
            TopForm::Define(slot, value) => {
                let head = self.engine.tree.first(value)?;
                let lambda = head.is_some_and(|head| self.is_id(head) && matches!(self.resolve(head), Ok(Binding::Keyword(Keyword::Form(Form::Lambda)))));
                self.defining = if lambda {
                    Some(slot)
                } else {
                    None
                };
                let expanded = self.expand_now(value);
                self.defining = None;
                Ok(module::Form::Define(slot, expanded?))
            }
            TopForm::TableType(declared, meta) => Ok(module::Form::Expr(self.lower_type(declared, meta)?)),
            TopForm::Expr(expr) => self.expand_now(expr).map(module::Form::Expr),
        }
    }

    /// Returns the warnings found so far, and forgets them.
    pub fn take_warnings(&mut self) -> Vec<module::Warning<'gc>> {
        std::mem::take(&mut self.engine.warnings)
    }

    /// Returns the finished module. Call it after all forms are compiled.
    pub fn finish(self) -> Result<Gc<'gc, Module>, OutOfMemory> {
        self.engine.finish()
    }

    /// Classifies `form`: a definition of a variable or a macro, a `require`, a `provide`, a `begin`, a `define-table-type`, or
    /// an expression. Macro uses at the head of `form` are expanded first.
    fn head(&mut self, form: Stx) -> Result<Head, ExpandError> {
        self.marked_head(form).map_err(|error| self.placed(error, form))
    }

    /// Takes the properties on `form` off a definition, and leaves them on an expression. An expression also gets a property for each macro that made it, if the core forms get properties.
    fn marked_head(&mut self, form: Stx) -> Result<Head, ExpandError> {
        let mut around = Vec::new();
        let head = self.head_of(form, &mut around)?;
        if let Head::Expr(mut expr) = head {
            for part in around.into_iter().rev() {
                expr = match part {
                    Around::Property(property) => self.engine.tree.with_property(expr, property)?,
                    Around::Macro(name) => self.with_macro_property(name, expr)?,
                };
            }
            return Ok(Head::Expr(expr));
        }
        let mut properties = Vec::new();
        for part in around {
            if let Around::Property(property) = part {
                properties.push(property);
            }
        }
        if properties.is_empty() {
            Ok(head)
        } else {
            Ok(Head::Marked(properties, Box::new(head)))
        }
    }

    /// Classifies `form` as [`Expander::head`] does. Adds the properties and the macros around it to `around`, outermost first.
    fn head_of(&mut self, mut form: Stx, around: &mut Vec<Around>) -> Result<Head, ExpandError> {
        loop {
            let before = around.len();
            let (head, alone) = if self.is_id(form) {
                (form, true)
            } else {
                match self.engine.tree.first(form)? {
                    Some(head) if self.is_id(head) => (head, false),
                    _ => return Ok(Head::Expr(form)),
                }
            };
            // An expression keeps its own properties. Those on a macro use go to what the macro makes.
            if let Some(properties) = self.engine.tree.properties(form)? {
                around.extend(self.proper(properties)?.into_iter().map(Around::Property));
            }
            let made = match self.resolve(head)? {
                Binding::Macro(macro_index) => {
                    if self.engine.core_has_properties() {
                        around.push(Around::Macro(head));
                    }
                    self.expand_macro(macro_index, form)?
                }
                _ if alone => {
                    around.truncate(before);
                    return Ok(Head::Expr(form));
                }
                Binding::Keyword(Keyword::Macro(kind)) => {
                    if self.engine.core_has_properties() {
                        around.push(Around::Macro(head));
                    }
                    self.transform(kind, form)?
                }
                Binding::Keyword(Keyword::Form(Form::Define)) => return Ok(Head::Define(form)),
                Binding::Keyword(Keyword::Form(Form::DefineSyntax)) => return Ok(Head::DefineSyntax(form)),
                Binding::Keyword(Keyword::Form(Form::DefineForSyntax)) => return Ok(Head::DefineForSyntax(form)),
                Binding::Keyword(Keyword::Form(Form::BeginForSyntax)) => return Ok(Head::BeginForSyntax(self.proper(form)?[1..].to_vec())),
                Binding::Keyword(Keyword::Form(Form::Require)) => return Ok(Head::Require(form)),
                Binding::Keyword(Keyword::Form(Form::Provide)) => return Ok(Head::Provide(form)),
                Binding::Keyword(Keyword::Form(Form::Begin)) => return Ok(Head::Begin(self.proper(form)?[1..].to_vec())),
                Binding::Keyword(Keyword::Form(Form::TableType)) => return Ok(Head::TableType(form)),
                Binding::Keyword(Keyword::Form(Form::Enum)) => return Ok(Head::Enum(form)),
                Binding::Core(CoreForm::Define) => return Ok(Head::Define(form)),
                Binding::Core(CoreForm::DefineSyntax) => return Ok(Head::DefineSyntax(form)),
                Binding::Core(CoreForm::Require) => return Ok(Head::Require(form)),
                Binding::Core(CoreForm::Provide) => return Ok(Head::Provide(form)),
                Binding::Core(CoreForm::Begin) => return Ok(Head::Begin(self.proper(form)?[1..].to_vec())),
                Binding::Core(CoreForm::TableType) => return Ok(Head::TableType(form)),
                _ => {
                    around.truncate(before);
                    return Ok(Head::Expr(form));
                }
            };
            form = self.at_use(made, form)?;
        }
    }

    /// Returns the identifier that the `define` form `form` binds, and the expression for its value. `(define (f . formals)
    /// body ...)` means `(define f (lambda formals body ...))`. `f` can itself be such a list, as in `(define ((f a) b) body ...)`.
    pub(crate) fn definition(&mut self, form: Stx) -> Result<(Stx, Stx), ExpandError> {
        let items = self.proper(form)?;
        match *items.as_slice() {
            [_, target, value] if self.is_id(target) => Ok((target, value)),
            [_, mut target, ref body @ ..] if !body.is_empty() && !self.is_id(target) => {
                let mut body = body.to_vec();
                loop {
                    self.check_no_property(target)?;
                    self.check_not_dotted(target)?;
                    let View::List(parts, tail) = self.engine.tree.view(target)? else { return Err(self.error(ExpandErrorKind::BadSyntax, target)) };
                    let Some((&name, params)) = parts.split_first() else { return Err(self.error(ExpandErrorKind::BadSyntax, target)) };
                    let formals = match (params, tail) {
                        ([], Some(rest)) => rest,
                        _ => self.engine.tree.list(params, tail, self.engine.tree.span(target))?,
                    };
                    let lambda = self.introduce("lambda", target)?;
                    let lambda = self.engine.tree.list(&[&[lambda, formals], body.as_slice()].concat(), None, self.engine.tree.span(form))?;
                    if self.is_id(name) {
                        return Ok((name, lambda));
                    }
                    (target, body) = (name, vec![lambda]);
                }
            }
            _ => Err(self.error(ExpandErrorKind::BadSyntax, form)),
        }
    }

    /// Defines a module variable for the identifier `id` in the top-level form `form`, and returns its slot.
    /// If `TOP` is the only scope of `id`, the module binds the variable by name. Otherwise the variable is private, and only identifiers
    /// with the scopes of `id` refer to it.
    pub(crate) fn define_top(&mut self, id: Stx, form: u32) -> Result<u32, ExpandError> {
        let slot = self.define_variable(id, form)?;
        let properties = self.properties_on(id)?;
        self.add_slot_properties(slot, &properties)?;
        self.add_defined_properties(slot)?;
        Ok(slot)
    }

    /// Does what [`Expander::define_top`] does, but leaves the properties out.
    pub(crate) fn define_variable(&mut self, id: Stx, form: u32) -> Result<u32, ExpandError> {
        let name = self.engine.tree.symbol(id).expect("definitions bind identifiers").value(self.engine.mc);
        if self.engine.tree.scopes_of(id)? == self.engine.top {
            return self.engine.module.define(name, form).map_err(|error| self.module_error(error, id));
        }
        let slot = self.engine.module.define_private(name, form).map_err(|error| self.module_error(error, id))?;
        self.bind(id, Binding::Slot(slot))?;
        Ok(slot)
    }

    /// Adds the properties around the form that is being declared to the variable in `slot`, which the form defines.
    pub(crate) fn add_defined_properties(&mut self, slot: u32) -> Result<(), ExpandError> {
        let properties = std::mem::take(&mut self.properties);
        let marked = self.add_slot_properties(slot, &properties);
        self.properties = properties;
        marked
    }

    /// Applies the built-in macro `kind` to its use `stx`. Flips a fresh scope on the macro's input and
    /// on its output.
    pub(crate) fn transform(&mut self, kind: Macro, stx: Stx) -> Result<Stx, ExpandError> {
        let intro = self.engine.tree.scopes.fresh()?;
        let input = self.engine.tree.with(stx, intro, Op::Flip)?;
        let output = self.derived(kind, input)?;
        Ok(self.engine.tree.with(output, intro, Op::Flip)?)
    }

    /// Returns a step that expands `forms`, the body of the form `stx`, and passes the core form to `then`.
    pub(crate) fn body_then(stx: Stx, forms: Vec<Stx>, then: impl FnOnce(&mut Self, Core<'gc>) -> Result<Ex<'a, 'gc>, ExpandError> + 'a) -> Result<Ex<'a, 'gc>, ExpandError> {
        Ok(Step::then(Call::Run(Box::new(move |this: &mut Self| this.body(stx, forms))), then))
    }

    /// Returns the first step of expanding `stx`: the finished core form, or a request to expand parts of `stx` first.
    fn expand(&mut self, stx: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        match self.engine.tree.view(stx)? {
            _ if self.engine.core_has_properties() && self.engine.tree.has_properties(stx) => self.marked_expression(stx),
            view => self.bare(stx, view),
        }
    }

    /// Expands `stx`, whose parts are `view`, without a look at the properties on it.
    pub(crate) fn bare(&mut self, stx: Stx, view: View<'gc>) -> Result<Ex<'a, 'gc>, ExpandError> {
        match view {
            View::Id => self.reference(stx),
            // As in Racket, a keyword such as `#:k` is not an expression. It must be quoted to be used as a value.
            View::Datum(value) if ragwort_common_types::symbol::Keyword::of(value).is_some() => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
            View::Datum(value) => Ok(Step::Done(Core::Quote(value))),
            View::Vector(_) => Ok(Step::Done(Core::Quote(self.strip(stx)?))),
            View::List(items, tail) => self.compound(stx, items, tail),
        }
    }

    fn compound(&mut self, stx: Stx, items: Vec<Stx>, tail: Option<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let Some(&head) = items.first() else { return Err(self.error(ExpandErrorKind::BadSyntax, stx)) };
        if self.is_id(head) {
            self.check_phase(head)?;
            match self.resolve(head)? {
                Binding::Keyword(Keyword::Form(form)) => return self.form(form, stx, items, tail),
                Binding::Keyword(Keyword::Macro(kind)) => {
                    let made = self.transform(kind, stx)?;
                    return self.made_by_macro(stx, head, made);
                }
                Binding::Keyword(Keyword::Aux(_)) => return Err(self.error(ExpandErrorKind::BadSyntax, head)),
                Binding::Core(form) => return self.core_form(form, stx, items, tail),
                Binding::Macro(macro_index) => {
                    let made = self.expand_macro(macro_index, stx)?;
                    return self.made_by_macro(stx, head, made);
                }
                Binding::Import(import) if tail.is_none() => {
                    if let &[_, first, second] = items.as_slice() {
                        self.check_kind_names(head, import, first, second)?;
                    }
                    return Self::exprs(after_head(items), move |this, args| {
                        import.callable(this.engine.mc, args.len()).map_err(|error| this.import_error(error, head))?;
                        Ok(Step::Done(Core::App(Box::new(Core::Import(import)), args, this.position(stx))))
                    });
                }
                _ => {}
            }
        }
        if tail.is_some() {
            return Err(self.error(ExpandErrorKind::BadSyntax, stx));
        }
        Self::expr(head, move |_, callee| Self::exprs(after_head(items), move |this, args| Ok(Step::Done(Core::App(Box::new(callee), args, this.position(stx))))))
    }

    fn form(&mut self, form: Form, stx: Stx, items: Vec<Stx>, tail: Option<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        if tail.is_some() {
            return Err(self.error(ExpandErrorKind::BadSyntax, stx));
        }
        match (form, &items[1..]) {
            (Form::Quote, &[datum]) => Ok(Step::Done(Core::Quote(self.strip(datum)?))),
            (Form::If, &[test, then]) => Self::exprs(vec![test, then], |_, parts| {
                let [test, then] = <[Core<'gc>; 2]>::try_from(parts).expect("two parts");
                Ok(Step::Done(Core::If(Box::new(test), Box::new(then), Box::new(Core::Quote(Value::VOID)))))
            }),
            (Form::If, &[test, then, other]) => Self::exprs(vec![test, then, other], |_, parts| {
                let [test, then, other] = <[Core<'gc>; 3]>::try_from(parts).expect("three parts");
                Ok(Step::Done(Core::If(Box::new(test), Box::new(then), Box::new(other))))
            }),
            (Form::Lambda, &[formals, ref body @ ..]) => self.lambda(stx, formals, body.to_vec()),
            (Form::Table, _) => self.core_form(CoreForm::Table, stx, items, None),
            (Form::Primitive(form), _) => self.core_form(form, stx, items, None),
            (Form::Interpolate, _) => self.core_form(CoreForm::Interpolate, stx, items, None),
            (Form::CaseLambda, clauses) => {
                let lambda = self.introduce("lambda", stx)?;
                self.case_lambda(stx, clauses.to_vec(), lambda)
            }
            (Form::Define | Form::Require | Form::Provide | Form::TableType | Form::Enum, _) => Err(self.error(ExpandErrorKind::Definition, stx)),
            (Form::Set, &[id, value]) if self.is_id(id) => self.set(id, value),
            (Form::Set, &[target, value]) if let Some((table, key)) = self.read_of_table(target)? => Self::exprs(vec![table, key, value], move |this, parts| {
                Ok(Step::Done(Core::Intrinsic(Prim::Intrinsic(Intrinsic::TableSet), parts, this.position(stx))))
            }),
            (Form::Begin, &[_, ..]) => self.sequence(items[1..].to_vec()),
            (Form::Let, &[name, _, _, ..]) if self.is_id(name) => Ok(Step::Tail(Call::Expr(self.transform(Macro::NamedLet, stx)?))),
            (Form::Let | Form::Letrec, &[binds, ref body @ ..]) => self.binding(stx, binds, body.to_vec(), form == Form::Letrec),
            (Form::DefineSyntax | Form::DefineForSyntax | Form::BeginForSyntax, _) => Err(self.error(ExpandErrorKind::Definition, stx)),
            (Form::LetSyntax | Form::LetrecSyntax, &[binds, ref body @ ..]) => self.let_syntax(stx, binds, body.to_vec(), form == Form::LetrecSyntax),
            (Form::SyntaxCase, &[input, literals, ref clauses @ ..]) => self.syntax_case(input, literals, clauses.to_vec()),
            (Form::WithSyntax, &[binds, ref body @ ..]) if !body.is_empty() => match self.pattern_names(binds)? {
                Some(bound) => self.with_pattern_names(stx, bound, body.to_vec()),
                None => Ok(Step::Tail(Call::Expr(self.transform(Macro::WithSyntax, stx)?))),
            },
            (Form::Syntax, &[template]) => Ok(Step::Done(self.syntax(template)?)),
            (Form::QuoteSyntax, &[datum]) => Ok(Step::Done(Core::Quote(self.engine.quote_pruned(datum)?))),
            _ => Err(self.error(ExpandErrorKind::BadSyntax, stx)),
        }
    }

    /// Returns whether `stx` gives the name of a value's kind: a call of `type-of` of the prelude, or a variable bound to one.
    pub(crate) fn names_kind(&mut self, stx: Stx) -> Result<bool, ExpandError> {
        if self.is_id(stx) {
            if self.kinds.is_empty() {
                return Ok(false);
            }
            return Ok(matches!(self.resolve(stx)?, Binding::Local(var) if self.kinds.contains(&var)));
        }
        let Some(head) = self.engine.tree.first(stx)? else { return Ok(false) };
        let mc = self.engine.mc;
        if !self.engine.tree.symbol(head).is_some_and(|symbol| self.kind_names.type_of.is(mc, symbol)) {
            return Ok(false);
        }
        let View::List(items, None) = self.engine.tree.view(stx)? else { return Ok(false) };
        if items.len() != 2 {
            return Ok(false);
        }
        Ok(matches!(self.resolve(head)?, Binding::Import(import) if self.is_core(import)))
    }

    /// Returns whether `import` is a binding of scheme/core or scheme/list.
    pub(crate) fn is_core(&self, import: module::Import<'gc>) -> bool {
        let mc = self.engine.mc;
        let Some(name) = Symbol::of(import.module.name(mc)) else { return false };
        self.kind_names.modules.iter().any(|module| module.is(mc, name))
    }

    /// Warns about each name that the call `(head first second)` compares the name of a kind with and that names no kind. Such a
    /// comparison is never true. The call is one of these, where `kind` is as [`Expander::names_kind`] says:
    ///
    /// ```text
    /// (eq? kind 'name)    (eq? 'name kind)    (memq kind '(name ...))
    /// ```
    ///
    /// and the same with `eqv?`, `equal?`, `memv` and `member`. `case` and `match` check their own names.
    fn check_kind_names(&mut self, head: Stx, import: module::Import<'gc>, first: Stx, second: Stx) -> Result<(), ExpandError> {
        let Some(name) = self.engine.tree.symbol(head) else { return Ok(()) };
        let mc = self.engine.mc;
        let listed = self.kind_names.members.iter().any(|member| member.is(mc, name));
        if !listed && !self.kind_names.compares.iter().any(|compare| compare.is(mc, name)) {
            return Ok(());
        }
        if !self.is_core(import) {
            return Ok(());
        }
        let names = if self.names_kind(first)? {
            second
        } else if !listed && self.names_kind(second)? {
            first
        } else {
            return Ok(());
        };
        let Some(datum) = self.quoted_datum(names)? else { return Ok(()) };
        if !listed {
            self.check_kind_name(datum);
            return Ok(());
        }
        if let View::List(items, None) = self.engine.tree.view(datum)? {
            for item in items {
                self.check_kind_name(item);
            }
        }
        Ok(())
    }

    /// Warns if `datum` is not a symbol that names a kind.
    pub(crate) fn check_kind_name(&mut self, datum: Stx) {
        let known = match self.engine.text(datum) {
            Some(name) => self.is_id(datum) && ragwort_common_core::kind::Kind::named(&name).is_some(),
            None => false,
        };
        if !known {
            self.engine.warn(module::WarningKind::UnknownKind, datum);
        }
    }

    /// Returns the datum of `stx`, if `stx` is `(quote datum)`.
    fn quoted_datum(&mut self, stx: Stx) -> Result<Option<Stx>, ExpandError> {
        let Some(head) = self.engine.tree.first(stx)? else { return Ok(None) };
        if !self.is_id(head) || !matches!(self.resolve(head)?, Binding::Keyword(Keyword::Form(Form::Quote))) {
            return Ok(None);
        }
        match *self.proper(stx)?.as_slice() {
            [_, datum] => Ok(Some(datum)),
            _ => Ok(None),
        }
    }

    pub(crate) fn reference(&mut self, id: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        self.check_phase(id)?;
        let place = match self.resolve(id)? {
            Binding::CompileTime(index) => {
                let cell = self.compile_time_box(index, id)?;
                return Ok(Step::Done(Core::Intrinsic(Prim::Intrinsic(Intrinsic::Unbox), vec![cell], self.position(id))));
            }
            Binding::Local(var) => Place::Local(var),
            Binding::Slot(slot) => match self.engine.module.constant(slot, self.form) {
                Some(value) => return Ok(Step::Done(Core::Quote(value))),
                None => self.engine.module.place(slot, self.form, self.defining),
            },
            Binding::Import(import) => {
                import.usable(self.engine.mc).map_err(|error| self.import_error(error, id))?;
                return Ok(Step::Done(Core::Import(import)));
            }
            Binding::Free => return Err(self.error(ExpandErrorKind::Unbound, id)),
            Binding::Macro(macro_index) => return Ok(Step::Tail(Call::Expr(self.expand_macro(macro_index, id)?))),
            Binding::Keyword(_) | Binding::Core(_) | Binding::Pattern { .. } => return Err(self.error(ExpandErrorKind::BadSyntax, id)),
        };
        Ok(Step::Done(Core::Ref(place)))
    }

    /// Returns the table and the key of `stx` if it is `(rg/intr table-ref table key)`, which `set!` takes as its target. The reader writes it for `table.key`.
    fn read_of_table(&mut self, stx: Stx) -> Result<Option<(Stx, Stx)>, ExpandError> {
        let View::List(items, None) = self.engine.tree.view(stx)? else { return Ok(None) };
        let &[head, name, table, key] = items.as_slice() else { return Ok(None) };
        if !self.is_id(head) || !self.is_id(name) || self.engine.primitive(name)? != Some(Prim::Intrinsic(Intrinsic::TableRef)) {
            return Ok(None);
        }
        if self.resolve(head)? != Binding::Keyword(Keyword::Form(Form::Primitive(CoreForm::Intrinsic))) {
            return Ok(None);
        }
        Ok(Some((table, key)))
    }

    /// Fails if `stx`, which stands where a form binds names, is a dotted name such as `a.b`. The form would take the list that the reader
    /// makes of it for a list of names.
    pub(crate) fn check_not_dotted(&mut self, stx: Stx) -> Result<(), ExpandError> {
        if self.read_of_table(stx)?.is_some() {
            return Err(self.error(ExpandErrorKind::DottedName, stx));
        }
        Ok(())
    }

    /// Returns the error for `stx`, which stands where a name must and is not one.
    pub(crate) fn not_a_name(&mut self, stx: Stx) -> ExpandError {
        if let Err(error) = self.check_not_dotted(stx) {
            return error;
        }
        match self.check_no_property(stx) {
            Ok(()) => self.error(ExpandErrorKind::BadSyntax, stx),
            Err(error) => error,
        }
    }

    /// Fails if `stx`, a list with a name in it, has a property, which nothing would read. A program that writes one there means the name.
    pub(crate) fn check_no_property(&self, stx: Stx) -> Result<(), ExpandError> {
        if !self.is_id(stx) && self.engine.tree.has_properties(stx) {
            return Err(self.error(ExpandErrorKind::MisplacedProperty, stx));
        }
        Ok(())
    }

    fn set(&mut self, id: Stx, value: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        let place = match self.resolve(id)? {
            Binding::Local(var) => {
                self.kinds.remove(&var);
                Place::Local(var)
            }
            Binding::Slot(slot) => {
                self.engine.module.assign(slot).map_err(|error| self.module_error(error, id))?;
                self.engine.module.assigned_place(slot, self.form, self.defining)
            }
            Binding::CompileTime(index) => {
                let cell = self.compile_time_box_to_assign(index, id)?;
                return Self::expr(value, move |this, value| Ok(Step::Done(Core::Intrinsic(Prim::Intrinsic(Intrinsic::SetBox), vec![cell, value], this.position(id)))));
            }
            Binding::Import(_) => return Err(self.error(ExpandErrorKind::Immutable, id)),
            Binding::Free => return Err(self.error(ExpandErrorKind::Unbound, id)),
            Binding::Keyword(_) | Binding::Core(_) | Binding::Macro(_) | Binding::Pattern { .. } => return Err(self.error(ExpandErrorKind::BadSyntax, id)),
        };
        Self::expr(value, move |_, value| Ok(Step::Done(Core::Set(place, Box::new(value)))))
    }

    /// Expands `stxs` as a sequence. The expressions run in order, and the last one gives the value.
    fn sequence(&mut self, mut stxs: Vec<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let last = stxs.pop().expect("sequences aren't empty");
        self.sequence_from(stxs.into_iter(), Vec::new(), last)
    }

    /// Expands the rest of a sequence. `before` holds the expressions still to expand before `last`. Each is bound to a variable that
    /// nothing reads, and the binding is added to `binds`.
    fn sequence_from(&mut self, mut before: std::vec::IntoIter<Stx>, mut binds: Vec<(Var, Core<'gc>)>, last: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        match before.next() {
            Some(stx) => {
                let var = self.fresh();
                Self::expr(stx, move |this, core| {
                    binds.push((var, core));
                    this.sequence_from(before, binds, last)
                })
            }
            None => Self::expr(last, move |_, last| {
                let body = if binds.is_empty() {
                    last
                } else {
                    Core::Let(binds, Box::new(last))
                };
                Ok(Step::Done(body))
            }),
        }
    }

    pub(crate) fn lambda(&mut self, stx: Stx, formals: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let scope = self.engine.lambda_scope()?;
        let formals = self.engine.tree.with(formals, scope, Op::Add)?;
        if !self.plain_formals(formals)? {
            return self.lambda_with(stx, formals, body, scope);
        }
        let (ids, rest) = match self.engine.tree.view(formals)? {
            View::Id => (Vec::new(), Some(formals)),
            View::List(ids, rest) => (ids, rest),
            _ => return Err(self.error(ExpandErrorKind::BadSyntax, formals)),
        };
        if let Some(&id) = ids.iter().chain(&rest).find(|&&id| !self.is_id(id)) {
            return Err(self.error(ExpandErrorKind::BadSyntax, id));
        }
        self.distinct(&[ids.as_slice(), rest.as_slice()].concat())?;
        let params: Vec<Var> = ids.iter().map(|&id| self.local(id)).collect::<Result<_, _>>()?;
        let rest = rest.map(|id| self.local(id)).transpose()?;
        let body = self.scoped(&body, scope)?;
        Self::body_then(stx, body, move |this, body| Ok(Step::Done(Core::Lambda(Lambda { id: this.lambda_id(), params, optional: 0, rest, body: Box::new(body), name: None, at: Position::of(this.engine.mc, this.engine.tree.span(stx)) }))))
    }

    /// Expands a `let` form, or a `letrec` form if `recursive`.
    fn binding(&mut self, stx: Stx, binds: Stx, body: Vec<Stx>, recursive: bool) -> Result<Ex<'a, 'gc>, ExpandError> {
        let scope = self.engine.binding_scope()?;
        let mut ids = Vec::new();
        let mut inits = Vec::new();
        let mut properties = Vec::new();
        self.check_no_property(binds)?;
        for bind in self.proper(binds)? {
            self.check_no_property(bind)?;
            let &[target, init] = self.proper(bind)?.as_slice() else { return Err(self.error(ExpandErrorKind::BadSyntax, bind)) };
            if !self.is_id(target) {
                self.check_no_property(target)?;
                return Err(self.error(ExpandErrorKind::BadSyntax, bind));
            }
            let mut id = target;
            if !recursive {
                // The names in a property mean what they mean in the value of the variable, which is not in the scope of the `let`.
                let found = self.properties_on(id)?;
                if !found.is_empty() {
                    id = self.engine.tree.with_properties(id, None)?;
                }
                properties.push(found);
            }
            ids.push(self.engine.tree.with(id, scope, Op::Add)?);
            inits.push(init);
        }
        self.distinct(&ids)?;
        if recursive {
            let vars: Vec<_> = ids.iter().map(|&id| self.local(id)).collect::<Result<_, _>>()?;
            let inits = self.scoped(&inits, scope)?;
            Self::exprs(inits, move |this, inits| this.binding_body(stx, body, scope, recursive, vars, inits))
        } else {
            let mut kinded = Vec::new();
            for (index, &init) in inits.iter().enumerate() {
                if self.names_kind(init)? {
                    kinded.push(index);
                }
            }
            Self::exprs(inits, move |this, inits| {
                let vars: Vec<Var> = ids.iter().map(|&id| this.local(id)).collect::<Result<_, _>>()?;
                for (&var, properties) in vars.iter().zip(&properties) {
                    this.add_local_properties(var, properties)?;
                }
                for index in kinded {
                    this.kinds.insert(vars[index]);
                }
                this.binding_body(stx, body, scope, recursive, vars, inits)
            })
        }
    }

    /// Expands the `body` of the `let` or `letrec` form `stx` in `scope`. The result binds `vars` to `inits` around the body.
    fn binding_body(&mut self, stx: Stx, body: Vec<Stx>, scope: Scope, recursive: bool, vars: Vec<Var>, inits: Vec<Core<'gc>>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let body = self.scoped(&body, scope)?;
        Self::body_then(stx, body, move |_, body| {
            let binds = vars.into_iter().zip(inits).collect();
            let body = Box::new(body);
            let bound = if recursive {
                Core::Letrec(binds, body)
            } else {
                Core::Let(binds, body)
            };
            Ok(Step::Done(bound))
        })
    }

    /// Expands a body. A body has definitions and expressions in any order, bound as by `letrec*`. Its last
    /// item must be an expression, which gives the value. `stx` is the form that owns the body.
    pub(crate) fn body(&mut self, stx: Stx, body: Vec<Stx>) -> Result<Ex<'a, 'gc>, ExpandError> {
        let scope = self.engine.binding_scope()?;
        let queue = Queued::all(self.scoped(&body, scope)?).collect();
        self.scan(Scan { stx, queue, properties: Vec::new(), items: Vec::new(), defined: Vec::new(), names: Vec::new() })
    }

    /// Scans the remaining forms of a body, then expands the definitions and expressions found. When a form defines a macro, the macro's transformer is created
    /// before the forms after it are scanned.
    fn scan(&mut self, mut scan: Scan<'gc>) -> Result<Ex<'a, 'gc>, ExpandError> {
        while let Some(next) = scan.queue.pop() {
            let form = match next {
                Queued::Form(form) => form,
                Queued::EndProperties(count) => {
                    scan.properties.truncate(scan.properties.len() - count);
                    continue;
                }
            };
            let head = match self.head(form)? {
                Head::Marked(properties, head) => {
                    scan.queue.push(Queued::EndProperties(properties.len()));
                    for property in properties {
                        scan.properties.push(self.read_property(property)?);
                    }
                    *head
                }
                head => head,
            };
            match head {
                Head::Define(form) => {
                    let (id, value) = self.definition(form)?;
                    scan.defined.push(id);
                    scan.names.push(id);
                    let var = self.local(id)?;
                    self.add_local_properties(var, &scan.properties)?;
                    if self.names_kind(value)? {
                        self.kinds.insert(var);
                    }
                    scan.items.push(Item::Define(var, value));
                }
                Head::DefineSyntax(form) => {
                    let (id, expr) = self.syntax_definition(form)?;
                    return self.transformer(expr, form, move |this, macro_index| {
                        scan.names.push(id);
                        this.bind(id, Binding::Macro(macro_index))?;
                        this.scan(scan)
                    });
                }
                Head::Require(form) | Head::Provide(form) | Head::TableType(form) | Head::Enum(form) | Head::DefineForSyntax(form) => return Err(self.error(ExpandErrorKind::Definition, form)),
                Head::BeginForSyntax(_) | Head::Marked(..) => return Err(self.error(ExpandErrorKind::Definition, form)),
                Head::Begin(forms) => scan.queue.extend(Queued::all(forms)),
                Head::Expr(expr) => scan.items.push(Item::Expr(expr)),
            }
        }
        self.distinct(&scan.names)?;
        let Some(Item::Expr(last)) = scan.items.pop() else { return Err(self.error(ExpandErrorKind::NoExpression, scan.stx)) };
        if scan.defined.is_empty() {
            let mut stxs: Vec<Stx> = scan.items.into_iter().filter_map(|item| if let Item::Expr(expr) = item {
                Some(expr)
            } else {
                None
            }).collect();
            stxs.push(last);
            return self.sequence(stxs);
        }
        let count = scan.items.len();
        self.defines(scan.items.into_iter(), Vec::with_capacity(count), last)
    }

    /// Expands the remaining `items` of a body and adds a binding for each to `binds`. An expression is bound to a fresh variable. The result is a `Core::Letrec` of `binds` around the
    /// `last` expression.
    fn defines(&mut self, mut items: std::vec::IntoIter<Item>, mut binds: Vec<(Var, Core<'gc>)>, last: Stx) -> Result<Ex<'a, 'gc>, ExpandError> {
        let (var, value) = match items.next() {
            None => return Self::expr(last, move |_, last| Ok(Step::Done(Core::Letrec(binds, Box::new(last))))),
            Some(Item::Define(var, value)) => (var, value),
            Some(Item::Expr(expr)) => (self.fresh(), expr),
        };
        Self::expr(value, move |this, core| {
            binds.push((var, core));
            this.defines(items, binds, last)
        })
    }

    /// Returns whether `stx` is an identifier that refers to the auxiliary keyword `aux`.
    pub(crate) fn is_aux(&mut self, stx: Stx, aux: Aux) -> Result<bool, ExpandError> {
        Ok(self.is_id(stx) && matches!(self.resolve(stx)?, Binding::Keyword(Keyword::Aux(found)) if found == aux))
    }
}
