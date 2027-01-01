//! Tests of [`expanded`]: a module is read as the runtime wrote it.

use std::fmt::{self, Write};

use crate::host::expanded::*;
use crate::host::support::{FUEL, Loader};
use crate::host::{Expanded, Host, PrintMode, Root};

const HEAP: u32 = 64 << 20;

struct Expander(Loader);

impl Expander {
    fn new() -> Self {
        Self(Loader::scheme(HEAP))
    }

    fn expand(&mut self, source: &str) -> (Host<'_>, Root) {
        let mut host = self.0.runtime.host().expect("memory");
        host.set_fuel(FUEL).expect("fuel");
        let libraries = host.push_root(&self.0.libraries).expect("room");
        match host.expand("main", &[("main.rg", source)], libraries, &[]).expect("an expansion") {
            Expanded::Data(data) => (host, data),
            Expanded::Failed(error) => {
                let error = host.push_root(&error).expect("room");
                panic!("{source}: {}", host.load_problem(error).expect("a problem"));
            }
        }
    }

    /// Expands `source` and returns the module, and its data as the runtime writes it.
    fn read(&mut self, source: &str) -> (Result<Module, ReadError>, String) {
        let (mut host, data) = self.expand(source);
        let module = Module::read(&mut host, &data, &[]);
        let slot = host.push_root(&data).expect("room");
        (module, host.print(slot, PrintMode::Write).expect("a text"))
    }

    /// Runs `source` and reads its last value as a module.
    fn read_value(&mut self, source: &str) -> Result<Module, ReadError> {
        let value = self.0.last(&format!("(require scheme) {source}"));
        Module::read(&mut self.0.runtime.host().expect("memory"), &value, &[])
    }
}

/// Writes a module as the data that it was read from. It recurses, so it is for small modules.
struct Writer<'m>(&'m Module, String);

impl Writer<'_> {
    fn module(module: &Module) -> String {
        let mut writer = Writer(module, String::new());
        writer.put(format_args!("((version 1) (module {}) (files", module.name));
        for file in &module.files {
            writer.put(format_args!(" {file:?}"));
        }
        writer.put(format_args!(") (variables"));
        for variable in &module.variables {
            writer.put(format_args!(" ({} ", variable.name));
            writer.properties(&variable.properties);
            writer.put(format_args!(" {})", Self::truth(variable.assigned)));
        }
        writer.put(format_args!(") (types"));
        for ty in &module.types {
            let kind = match ty.kind {
                TypeKind::Table => "table",
                TypeKind::Enum => "enum",
                TypeKind::Variant => "variant",
            };
            writer.put(format_args!(" ({kind} {} {} {} {} {} (", ty.name, ty.slot.0, ty.type_slot.0, ty.test.0, Self::truth(ty.constructor)));
            for (index, field) in ty.fields.iter().enumerate() {
                writer.space(index);
                writer.put(format_args!("({} ", field.name));
                writer.properties(&field.properties);
                writer.put(format_args!(" {})", Self::truth(field.mutable)));
            }
            writer.put(format_args!("))"));
        }
        writer.put(format_args!(") (provide"));
        for provided in &module.provides {
            match &provided.what {
                ProvidedKind::Variable(slot) => writer.put(format_args!(" (variable {} {})", provided.name, slot.0)),
                ProvidedKind::Syntax => writer.put(format_args!(" (syntax {})", provided.name)),
                ProvidedKind::Import { module, slot, original } => {
                    writer.put(format_args!(" (import {} {module} {} {})", provided.name, slot.0, original.as_deref().unwrap_or("#f")));
                }
            }
        }
        writer.put(format_args!(") (forms"));
        for form in &module.forms {
            let value = match form {
                Form::Define(slot, value) => {
                    writer.put(format_args!(" (define {} ", slot.0));
                    *value
                }
                Form::Expression(value) => {
                    writer.put(format_args!(" (expression "));
                    *value
                }
                Form::DefineTypes(value) => {
                    writer.put(format_args!(" (define-types "));
                    *value
                }
            };
            writer.expression(value);
            writer.put(format_args!(")"));
        }
        writer.put(format_args!("))"));
        writer.1
    }

    fn put(&mut self, text: fmt::Arguments<'_>) {
        self.1.write_fmt(text).expect("a string takes any text");
    }

    fn space(&mut self, index: usize) {
        if index > 0 {
            self.1.push(' ');
        }
    }

    fn truth(truth: bool) -> &'static str {
        if truth {
            "#t"
        } else {
            "#f"
        }
    }

    fn properties(&mut self, properties: &[Property]) {
        self.put(format_args!("("));
        for (index, property) in properties.iter().enumerate() {
            self.space(index);
            self.property(property);
        }
        self.put(format_args!(")"));
    }

    fn property(&mut self, property: &Property) {
        self.put(format_args!("({}", property.key));
        if let Some(datum) = property.datum {
            self.put(format_args!(" "));
            self.datum(datum);
        }
        self.put(format_args!(")"));
    }

    fn data(&mut self, items: &[DatumId]) {
        for (index, &item) in items.iter().enumerate() {
            self.space(index);
            self.datum(item);
        }
    }

    fn datum(&mut self, id: DatumId) {
        match self.0.datum(id) {
            Datum::Integer(number) => self.put(format_args!("{number}")),
            Datum::Number(text) | Datum::Symbol(text) => self.put(format_args!("{text}")),
            Datum::Real(real) => self.put(format_args!("{real:?}")),
            Datum::Boolean(truth) => self.put(format_args!("{}", Self::truth(*truth))),
            Datum::Char(letter) => self.put(format_args!("#\\{letter}")),
            Datum::String(text) => self.put(format_args!("{text:?}")),
            Datum::Keyword(name) => self.put(format_args!("#:{name}")),
            Datum::Null => self.put(format_args!("()")),
            Datum::Nil => self.put(format_args!("#nil")),
            Datum::None => self.put(format_args!("#none")),
            Datum::Void => self.put(format_args!("#<void>")),
            Datum::List(items, tail) => {
                self.put(format_args!("("));
                self.data(items);
                if let Some(tail) = tail {
                    self.put(format_args!(" . "));
                    self.datum(*tail);
                }
                self.put(format_args!(")"));
            }
            Datum::Vector(items) => {
                self.put(format_args!("#("));
                self.data(items);
                self.put(format_args!(")"));
            }
            Datum::TableType(id) => self.put(format_args!("#<table-type:{}>", self.0.table_type(*id))),
            Datum::Table(_) => self.put(format_args!("#<table>")),
            Datum::Other(kind) => self.put(format_args!("#<{}>", kind.name())),
        }
    }

    fn binder(&mut self, binder: &Binder) {
        self.put(format_args!("({} {} ", binder.local.0, binder.name.as_deref().unwrap_or("#f")));
        self.properties(&binder.properties);
        self.put(format_args!(")"));
    }

    fn bindings(&mut self, bindings: &[Binding]) {
        self.put(format_args!(" ("));
        for (index, binding) in bindings.iter().enumerate() {
            self.space(index);
            self.put(format_args!("("));
            self.binder(&binding.binder);
            self.also(&[binding.value]);
            self.put(format_args!(")"));
        }
        self.put(format_args!(")"));
    }

    fn clause(&mut self, clause: &Clause) {
        self.put(format_args!(" ({} (", clause.id));
        for (index, parameter) in clause.parameters.iter().enumerate() {
            self.space(index);
            self.put(format_args!("("));
            self.binder(&parameter.binder);
            self.also(parameter.default.as_slice());
            self.put(format_args!(")"));
        }
        self.put(format_args!(") "));
        match &clause.rest {
            Some(rest) => self.binder(rest),
            None => self.put(format_args!("#f")),
        }
        self.also(&[clause.body]);
        self.put(format_args!(")"));
    }

    /// Writes each expression after a space.
    fn also(&mut self, values: &[ExpressionId]) {
        for &value in values {
            self.put(format_args!(" "));
            self.expression(value);
        }
    }

    fn expression(&mut self, id: ExpressionId) {
        let module = self.0;
        let expression = module.expression(id);
        let head = match expression {
            Expression::Quote(_) => "quote",
            Expression::Undefined => "undefined",
            Expression::Local(_) => "local",
            Expression::Variable(_) => "variable",
            Expression::Import { .. } => "import",
            Expression::If { .. } => "if",
            Expression::Switch { .. } => "switch",
            Expression::Let(..) => "let",
            Expression::Letrec(..) => "letrec",
            Expression::SetLocal(..) => "set-local",
            Expression::SetVariable(..) => "set-variable",
            Expression::Call(..) => "call",
            Expression::Primitive { spread: false, .. } => "primitive",
            Expression::Primitive { spread: true, .. } => "apply-primitive",
            Expression::Lambda(_) => "lambda",
            Expression::CaseLambda(_) => "case-lambda",
            Expression::Loop { .. } => "loop",
            Expression::Block(..) => "block",
            Expression::Break(..) => "break",
            Expression::Continue(..) => "continue",
            Expression::Receive { .. } => "receive",
            Expression::Guard { .. } => "guard",
            Expression::Property(..) => "property",
        };
        self.put(format_args!("({head} "));
        match module.place(id) {
            Some(place) => self.put(format_args!("({} {} {})", place.file, place.start, place.end)),
            None => self.put(format_args!("#f")),
        }
        match expression {
            Expression::Quote(datum) => {
                self.put(format_args!(" "));
                self.datum(*datum);
            }
            Expression::Undefined => {}
            Expression::Local(local) => self.put(format_args!(" {}", local.0)),
            Expression::Variable(slot) => self.put(format_args!(" {}", slot.0)),
            Expression::Import { module, slot, name } => self.put(format_args!(" {module} {} {}", slot.0, name.as_deref().unwrap_or("#f"))),
            Expression::If { test, then, other } => self.also(&[*test, *then, *other]),
            Expression::Switch { index, arms, other } => {
                self.also(&[*index]);
                self.put(format_args!(" ("));
                for (number, &arm) in arms.iter().enumerate() {
                    self.space(number);
                    self.expression(arm);
                }
                self.put(format_args!(")"));
                self.also(&[*other]);
            }
            Expression::Let(bindings, body) | Expression::Letrec(bindings, body) => {
                self.bindings(bindings);
                self.also(&[*body]);
            }
            Expression::SetLocal(LocalId(number), value) | Expression::SetVariable(VariableSlot(number), value) | Expression::Block(Label(number), value) | Expression::Break(Label(number), value) => {
                self.put(format_args!(" {number}"));
                self.also(&[*value]);
            }
            Expression::Call(procedure, arguments) => {
                self.also(&[*procedure]);
                self.also(arguments);
            }
            Expression::Primitive { library, name, arguments, .. } => {
                let library = match library {
                    Library::Intrinsic => "intrinsic",
                    Library::Request => "request",
                    Library::Machine => "machine",
                    Library::Host => "host",
                };
                self.put(format_args!(" {library} {name}"));
                self.also(arguments);
            }
            Expression::Lambda(clause) => self.clause(clause),
            Expression::CaseLambda(clauses) => {
                for clause in clauses {
                    self.clause(clause);
                }
            }
            Expression::Loop { label, bindings, body } => {
                self.put(format_args!(" {}", label.0));
                self.bindings(bindings);
                self.also(&[*body]);
            }
            Expression::Continue(label, values) => {
                self.put(format_args!(" {}", label.0));
                self.also(values);
            }
            Expression::Receive { binders, producer, body } => {
                self.put(format_args!(" ("));
                for (index, binder) in binders.iter().enumerate() {
                    self.space(index);
                    self.binder(binder);
                }
                self.put(format_args!(")"));
                self.also(&[*producer, *body]);
            }
            Expression::Guard { binder, body, handler } => {
                self.put(format_args!(" "));
                self.binder(binder);
                self.also(&[*body, *handler]);
            }
            Expression::Property(property, value) => {
                self.put(format_args!(" "));
                self.property(property);
                self.also(&[*value]);
            }
        }
        self.put(format_args!(")"));
    }
}

/// Nothing of the data is lost: each module, written again, is the text that the runtime writes. The programs have each kind of expression, constant and entry.
#[test]
fn a_module_is_read_as_the_runtime_writes_it() {
    let mut expander = Expander::new();
    let long = "a text that is too long for a value word, and with ".repeat(30);
    let programs = [
        "(define x 5) (define y -1.5) x (set! x y)".to_string(),
        "(define all '(1 -2.5 #t #f \"text\" sym #\\a #:key () #nil #none (a . b) (1 (2 (3))) #(1 #(2) x)))".to_string(),
        format!("(define s \"{long}\") (define n '(123456789012345678901234567890 1/3 -7/2 1+2i 4611686018427387904 9223372036854775807)) (define a-name-that-is-longer-than-seven 'and-{})", "x".repeat(600)),
        "(define (f a [b (list a)] . rest) (let ((c (if a b rest))) (set! c 1) (letrec ((g (lambda (x) (g c)))) (g 1))))".to_string(),
        "(define f (case-lambda [() 1] [(a) a] [(a . b) b])) (provide f (rename-out (f g)) map m) (define-syntax-rule (m) 1)".to_string(),
        "(define (f x) (guard (e (#t (raise e))) (call-with-values (lambda () (values x 1)) list)))".to_string(),
        "(rg/loop l ((i 0)) (if (rg/intr < i 9) (rg/continue l 1) (rg/break l i))) (rg/block b (rg/break b 1)) (rg/intr/apply append '(1) '((2) (3)))".to_string(),
        "(define-values (a b) (values 1 2)) (let-values (((x y) (values a b))) (list x y))".to_string(),
        "(define (f x) (case x ((0) 'a) ((1) 'b) ((2) 'c) ((3) 'd) ((4) 'e) (else 'f)))".to_string(),
        "(struct point (x [y #:mutable])) (enum shape (circle r) empty) (define p (point 1 2)) p.x (match (shape:circle 1) [(shape:circle r) r] [_ 0])".to_string(),
        "#^\"A text.\" (define (#^(k (a . b)) f #^(type Int) x) #^(inline) (+ x 1)) (define-syntax-rule (twice x) (begin x x)) (twice (f 1))".to_string(),
        "(require scheme/typed) (struct: Point ([x Int] [y Float? #:mutable])) (define: (g [p Point] [n Int]) -> (List Point) (if (int? n) (the (List Point) (list p)) '()))".to_string(),
    ];
    for program in programs {
        let source = format!("(require scheme)\n{program}");
        let (module, text) = expander.read(&source);
        let module = module.unwrap_or_else(|error| panic!("{program}: {error}"));
        // The one table of a variant without fields is written as its name.
        let plain = text.replace("(quote #f shape:empty)", "(quote #f #<table>)");
        let written = Writer::module(&module);
        let same = written.bytes().zip(plain.bytes()).take_while(|(left, right)| left == right).count();
        let from = same.saturating_sub(60);
        assert!(written == plain, "{program}:\n{}\n{}", written[from..].chars().take(160).collect::<String>(), plain[from..].chars().take(160).collect::<String>());
    }
}

/// Reading and dropping needs no stack for nested code.
#[test]
fn deep_code_and_data_need_no_recursion() {
    let mut expander = Expander::new();
    let depth = 2_000;
    let source = format!("(require scheme) (define (f x) {}x{}) (define d '{}{})", "(car ".repeat(depth), ")".repeat(depth), "(".repeat(depth), ")".repeat(depth));
    let (module, _) = expander.read(&source);
    let module = module.expect("a module");
    // The parts of the forms are all of its expressions.
    let mut todo: Vec<ExpressionId> = module.forms.iter().map(|&(Form::Define(_, value) | Form::Expression(value) | Form::DefineTypes(value))| value).collect();
    let mut count = 0;
    while let Some(id) = todo.pop() {
        count += 1;
        todo.extend(module.expression(id).parts());
    }
    assert_eq!(count, module.expressions().count());
    assert!(module.expressions().filter(|expression| matches!(expression, Expression::Call(..))).count() >= depth);
}

/// The parts of a constant can be shared, and are read once. A constant in itself is refused.
#[test]
fn shared_and_cyclic_constants() {
    let mut expander = Expander::new();
    let quoted = "(define (module x) `((version 1) (forms (expression (quote #f ,x)))))";
    // Each level holds the one below twice, so the constant has 2^60 leaves.
    let module = expander.read_value(&format!("{quoted} (let loop ((n 60) (x 'leaf)) (if (= n 0) (module x) (loop (- n 1) (cons x (vector x)))))")).expect("a module");
    let [Form::Expression(value)] = *module.forms.as_slice() else { panic!("{:?}", module.forms) };
    let Expression::Quote(mut datum) = *module.expression(value) else { panic!("no constant") };
    let mut depth = 0;
    while let Datum::List(items, Some(tail)) = module.datum(datum) {
        let Datum::Vector(shared) = module.datum(*tail) else { panic!("{:?}", module.datum(*tail)) };
        assert!(depth == 59 || *shared == *items, "level {depth} is read twice");
        datum = items[0];
        depth += 1;
    }
    assert_eq!((depth, module.datum(datum)), (60, &Datum::Symbol("leaf".to_string())));
    for cyclic in ["(define v (vector 1 2)) (vector-set! v 1 v) (module v)", "(define v (vector 1 2)) (vector-set! v 1 (list 1 (list v v) v)) (module (list 3 v))"] {
        assert_eq!(expander.read_value(&format!("{quoted} {cyclic}")).map(|_| ()), Err(ReadError::Cyclic), "{cyclic}");
    }
    let twice = "(define v (vector 1 2)) (module (list v (list v v) (vector v) v))";
    assert!(expander.read_value(&format!("{quoted} {twice}")).is_ok());
}

/// The table of a variant without fields is a constant, which says its type.
#[test]
fn the_table_of_a_variant_has_its_type() {
    let mut expander = Expander::new();
    let source = "(require scheme) (enum shape (circle r) empty none) (define a shape:empty) (define b (list shape:none shape:empty-type))";
    let (mut host, data) = expander.expand(source);
    let module = Module::read(&mut host, &data, &[]).expect("a module");
    let (mut tables, mut types) = (Vec::new(), Vec::new());
    for form in &module.forms {
        let Form::Define(_, value) = form else { continue };
        let mut todo = vec![*value];
        while let Some(id) = todo.pop() {
            let expression = module.expression(id);
            if let Expression::Quote(datum) = expression {
                match module.datum(*datum) {
                    Datum::Table(ty) => tables.push(*ty),
                    Datum::TableType(ty) => types.push(*ty),
                    _ => {}
                }
            }
            todo.extend(expression.parts());
        }
    }
    let mut names: Vec<&str> = tables.iter().map(|ty| module.table_type(*ty)).collect();
    names.sort_unstable();
    assert_eq!(names, ["shape:empty", "shape:none"]);
    assert!(types.iter().all(|ty| tables.contains(ty)) && types.len() == 1, "{types:?} {tables:?}");
}

/// The names in a property say what they refer to.
/// Types with one name have numbers of their own, and the caller can know some of them already.
#[test]
fn types_of_tables_are_told_apart() {
    let mut expander = Expander::new();
    // The runtime prints both types in the same way.
    let source = "(require scheme) (define-syntax-rule (another) (struct point (y))) (struct point (x)) (another) (define a point-type) (define b (list point-type))";
    let (mut host, data) = expander.expand(source);
    let module = Module::read(&mut host, &data, &[]).expect("a module");
    let mut constants = Vec::new();
    for expression in module.expressions() {
        if let Expression::Quote(datum) = expression
            && let Datum::TableType(id) = *module.datum(*datum)
        {
            constants.push(id);
        }
    }
    assert!(constants.iter().all(|id| module.table_type(*id) == "point"));
    constants.sort_by_key(|id| id.0);
    constants.dedup();
    assert_eq!(constants, [TableTypeId(0), TableTypeId(1)]);

    // The variable of a loaded module holds the type that other modules see.
    let mut host = expander.0.runtime.host().expect("memory");
    let chunk = {
        let libraries = host.push_root(&expander.0.libraries).expect("room");
        match host.load("lib", &[("lib.rg", "(require scheme) (struct point (x)) (define late 1)")], libraries, &[]).expect("a load") {
            crate::host::Loaded::Compiled(chunk) => chunk,
            crate::host::Loaded::Failed(_) => panic!("the module is right"),
        }
    };
    assert_eq!(host.push_variable(&chunk.module, 1_000).expect("a module"), None);
    let slot = host.push_variable(&chunk.module, 0).expect("a module").expect("a variable");
    // Nothing ran yet.
    assert_eq!(host.base().slot(slot).expect("a value").kind(), crate::host::base::Kind::Object);
    let text = host.push_string("no module").expect("room");
    let text = host.root_slot(text).expect("room");
    assert!(host.push_variable(&text, 0).is_err());
}

#[test]
fn names_in_properties() {
    let mut expander = Expander::new();
    let (module, _) = expander.read("(require scheme) (define y 1) (define-syntax-rule (m) 1) (define #^(k (Free y car m)) x 1)");
    let module = module.expect("a module");
    let variable = module.variables.iter().find(|variable| variable.name == "x").expect("the variable");
    let datum = variable.properties[0].datum.expect("a datum");
    let Datum::List(names, None) = module.datum(datum) else { panic!("{:?}", module.datum(datum)) };
    assert_eq!(module.datum(names[0]), &Datum::Symbol("Free".to_string()));
    assert_eq!(module.name(names[0]), None);
    let slot = module.variables.iter().position(|variable| variable.name == "y").expect("the variable") as u32;
    assert_eq!(module.name(names[1]), Some(Name { name: "y", means: Meaning::Variable(VariableSlot(slot)) }));
    assert!(matches!(module.name(names[2]), Some(Name { name: "car", means: Meaning::Import { module: "scheme/list", .. } })), "{:?}", module.name(names[2]));
    assert_eq!(module.name(names[3]), Some(Name { name: "m", means: Meaning::Other }));
}

/// Data that is no module fails, and does not panic.
#[test]
fn other_data_is_refused() {
    let mut expander = Expander::new();
    for (data, error) in [
        ("5", ReadError::Malformed("the module")),
        ("(5)", ReadError::Malformed("an entry of the module")),
        ("()", ReadError::Malformed("the version")),
        ("((version 2))", ReadError::Version(2)),
        ("((version 1) (forms (expression (strange #f))))", ReadError::Malformed("an expression")),
        ("((version 1) (forms (expression (if #f (local #f 0)))))", ReadError::Malformed("an expression")),
        ("((version 1) (forms (expression (local #f -1))))", ReadError::Malformed("an expression")),
        ("((version 1) (forms (expression (local (0 1) 1))))", ReadError::Malformed("a place")),
    ] {
        assert_eq!(expander.read_value(&format!("'{data}")).map(|_| ()), Err(error), "{data}");
    }
}
