//! Compares the definition files with the runtime.
//!
//! The kernel checks most definitions, but not that the library behaves like them. So each definition runs next to the procedure that it stands for, on many arguments. The
//! trusted types are compared with what the procedures return. All of this is made from the files, so a new entry is compared too.

use std::collections::{HashMap, HashSet};

use ragwort_optimizer::{Compiled, Session, Verdict};
use ragwort_typechk::elab::Definitions;
use ragwort_typechk::sexpr::{SExpr, SExprKind, Shape};

/// What the tests share in ragwort: calls with all combinations of arguments, and what happened in them.
const PRELUDE: &str = "(require scheme scheme/typed)
(define seen '())
(define failures '())
(define compared 0)
(define (fail! . parts) (set! failures (cons parts failures)))
; A procedure that remembers its arguments and returns one result after the other.
(define (sample-procedure results)
  (lambda args
    (set! seen (cons args seen))
    (list-ref results (modulo (length seen) (length results)))))
(define (outcome procedure args)
  (set! seen '())
  (let ((result (guard (raised (#t 'raised)) (list 'returned (apply procedure args)))))
    (cons result seen)))
(define (for-each-combination f samples)
  (let loop ((samples (reverse samples)) (args '()))
    (if (null? samples)
        (begin (set! compared (+ compared 1)) (f args))
        (for-each (lambda (sample) (loop (cdr samples) (cons sample args))) (car samples)))))
(define (same! name mine library samples)
  (for-each-combination
    (lambda (args) (if (equal? (outcome mine args) (outcome library args)) (void) (fail! name args (outcome mine args) (outcome library args))))
    samples))
(define (returns! name library total right? samples)
  (for-each-combination
    (lambda (args)
      (let ((result (car (outcome library args))))
        (if (if (eq? result 'raised) (not total) (right? (cadr result))) (void) (fail! name args result))))
    samples))
(define (tests! name test value expected)
  (set! compared (+ compared 1))
  (if (eq? (test value) expected) (void) (fail! name value expected)))
(define (computes! name args value expected)
  (set! compared (+ compared 1))
  (if (equal? value expected) (void) (fail! name args value expected)))
";

/// A value of each kind, with the narrowest type that has a name.
const VALUES: &[(&str, &str)] = &[
    ("5", "Int"),
    ("-1000000000000000000000000000000", "Int"),
    ("1.5", "Float"),
    ("+nan.0", "Float"),
    ("1/2", "Number"),
    ("1+2i", "Number"),
    ("\"a\"", "String"),
    ("'a", "Symbol"),
    ("'#:a", "Keyword"),
    ("#\\a", "Char"),
    ("#t", "Bool"),
    ("#f", "Bool"),
    ("#nil", "Nil"),
    ("#none", "None"),
    ("'()", "Null"),
    ("(void)", "Void"),
    ("(cons 1 2)", "Pair"),
    ("(list 1)", "List"),
    ("(vector 1)", "Vector"),
    ("(box 1)", "Box"),
    ("{'a 1}", "Table"),
    ("car", ""),
];

/// Helpers of other definitions, which the library does not have.
const HELPERS: &[&str] = &["reverse-onto"];

/// The definition files as they are read, without any check.
struct Files {
    forms: Vec<SExpr>,
    /// The procedure of the library for each alternative of an overload.
    library: HashMap<String, String>,
    /// The position of each field of a pair.
    fields: HashMap<String, usize>,
    defined: HashSet<String>,
}

impl Files {
    fn read(sources: &[String]) -> Self {
        let mut files = Self { forms: Vec::new(), library: HashMap::new(), fields: HashMap::new(), defined: HashSet::new() };
        for source in sources {
            files.forms.extend(SExpr::read_all(source).expect("the file is well formed"));
        }
        for form in &files.forms {
            match form.call().expect("a definition") {
                ("overload:", [name, alternatives @ ..]) => {
                    for alternative in alternatives.iter().filter_map(SExpr::symbol) {
                        files.library.insert(alternative.to_string(), Self::name(name));
                    }
                }
                ("primitive-each:", [name, types, ..]) => {
                    for ty in &types.items().expect("the types")[1..] {
                        files.library.insert(format!("{}/{}", Self::name(name), Self::name(ty).to_lowercase()), Self::name(name));
                    }
                }
                ("enum:", [_, variants @ ..]) => {
                    for (_, fields) in variants.iter().filter_map(SExpr::call) {
                        for (index, field) in fields.iter().enumerate() {
                            files.fields.insert(Self::name(&field.items().expect("a field")[0]), index);
                        }
                    }
                }
                ("total:" | "define:", [header, ..]) => {
                    files.defined.insert(header.call().expect("a header").0.to_string());
                }
                _ => {}
            }
        }
        files
    }

    fn name(form: &SExpr) -> String {
        form.symbol().expect("a name").to_string()
    }

    fn library_name<'f>(&'f self, name: &'f str) -> &'f str {
        self.library.get(name).map_or(name, String::as_str)
    }

    /// Returns the definition as a procedure of ragwort, with lists in their native form.
    fn procedure(&self, header: &[SExpr], body: &SExpr) -> String {
        let params: Vec<String> = Self::params(header).iter().map(|(name, _)| name.clone()).collect();
        format!("(lambda ({}) {})", params.join(" "), self.code(body))
    }

    /// Returns the parameters with a type. Type variables and proofs do not exist at run time.
    fn params(header: &[SExpr]) -> Vec<(String, SExpr)> {
        let mut params = Vec::new();
        for param in header {
            if let Some([name, ty]) = param.items()
                && !Self::is_type_vars(param)
            {
                params.push((Self::name(name), ty.clone()));
            }
        }
        params
    }

    fn is_type_vars(param: &SExpr) -> bool {
        param.items().is_some_and(|items| items.iter().all(|item| item.symbol().is_some_and(|name| matches!(name, "a" | "b" | "c" | "d" | "k" | "v")))) 
    }

    fn type_vars(header: &[SExpr]) -> Vec<String> {
        match header.first() {
            Some(first) if Self::is_type_vars(first) => first.items().expect("names").iter().map(Self::name).collect(),
            _ => Vec::new(),
        }
    }

    fn code(&self, form: &SExpr) -> String {
        match &form.kind {
            SExprKind::Symbol(name) => match name.rsplit_once('.') {
                Some((value, field)) if self.fields.contains_key(field) => format!("({} {value})", ["car", "cdr"][self.fields[field]]),
                _ => match name.as_str() {
                    "Nil" => "'()".to_string(),
                    "Cons" | "MakePair" => "cons".to_string(),
                    name if self.defined.contains(name) => format!("my/{name}"),
                    name => name.to_string(),
                },
            },
            SExprKind::List(_, items, None) => match form.call() {
                Some(("quote", [_])) => Self::text(form),
                Some(("absurd", _)) => "(error \"this never runs\")".to_string(),
                Some(("match", [value, arms @ ..])) => {
                    let mut clauses = String::new();
                    for arm in arms {
                        let [pattern, body] = arm.items().expect("an arm") else { panic!("an arm") };
                        clauses += &match pattern.call() {
                            None => format!("((null? matched) {})", self.code(body)),
                            Some((_, [first, rest])) => format!("((pair? matched) (let (({} (car matched)) ({} (cdr matched))) {}))", Self::text(first), Self::text(rest), self.code(body)),
                            Some(_) => panic!("a pattern with another number of fields"),
                        };
                    }
                    format!("(let ((matched {})) (cond {clauses}))", self.code(value))
                }
                _ => format!("({})", items.iter().map(|item| self.code(item)).collect::<Vec<_>>().join(" ")),
            },
            _ => Self::text(form),
        }
    }

    fn text(form: &SExpr) -> String {
        match &form.kind {
            SExprKind::Int(value) => value.to_string(),
            SExprKind::Bool(true) => "#t".to_string(),
            SExprKind::Bool(false) => "#f".to_string(),
            SExprKind::String(text) => format!("{text:?}"),
            SExprKind::Symbol(name) => name.clone(),
            SExprKind::List(Shape::Round | Shape::Square, items, None) => format!("({})", items.iter().map(Self::text).collect::<Vec<_>>().join(" ")),
            other => panic!("no text for {other:?}"),
        }
    }
}

/// Which basic type stands for each type variable.
type Chosen = HashMap<String, &'static str>;

struct Samples;

impl Samples {
    /// Returns an expression for a list of values of the type.
    fn of(ty: &SExpr, chosen: &Chosen) -> String {
        if let Some(name) = ty.symbol() {
            return match chosen.get(name).copied().unwrap_or(name) {
                "Int" => "(list 0 1 2 -3 4611686018427387904 -1000000000000000000000000000000)",
                "Float" => "(list 0.0 1.5 -2.5 1e300 +inf.0 +nan.0)",
                "Number" => "(list 0 2 1.5 -1/2 1+2i 1000000000000000000000000000000 +inf.0)",
                "String" => "(list \"\" \"a\" \"b c\")",
                "Symbol" => "(list 'a 'b '||)",
                "Bool" => "(list #t #f)",
                "Any" => "(list #f 1 #nil \"a\" '())",
                "Void" => "(list (void))",
                "Null" => "(list '())",
                other => panic!("no samples of `{other}`"),
            }
            .to_string();
        }
        match ty.call().expect("a type") {
            ("List", [item]) => {
                let items = Self::of(item, chosen);
                format!("(let ((items {items})) (list '() (list (car items)) (list (cadr items) (car items)) items))")
            }
            ("Pair", [first, second]) => {
                let (first, second) = (Self::of(first, chosen), Self::of(second, chosen));
                format!("(let ((firsts {first}) (seconds {second})) (list (cons (car firsts) (car seconds)) (cons (cadr firsts) (cadr seconds)) (cons (car firsts) (caddr seconds))))")
            }
            ("Nullable", [inner]) => format!("(cons #nil {})", Self::of(inner, chosen)),
            ("Vector" | "FrozenVector" | "ReadVector", [item]) => format!("(let ((items {})) (list (list->vector items) (vector) (vector (car items))))", Self::of(item, chosen)),
            ("Box" | "ReadBox", [item]) => format!("(map box {})", Self::of(item, chosen)),
            ("Table" | "FrozenTable" | "ReadTable", [key, value]) => {
                // Reading has to work for both kinds.
                let first = "(table (car keys) (car values) (cadr keys) (cadr values))";
                let tables = match ty.call() {
                    Some(("Table", _)) => format!("(list {first} (make-table) (table (cadr keys) (car values)))"),
                    _ => format!("(list (table-freeze! {first}) (make-table) (table (cadr keys) (car values)) (table-freeze! (make-table)))"),
                };
                let (keys, values) = (Self::of(key, chosen), Self::of(value, chosen));
                format!("(let ((keys {keys}) (values {values})) {tables})")
            }
            ("->" | "=>", [_, result]) => format!("(list (sample-procedure {}))", Self::of(result, chosen)),
            (other, _) => panic!("no samples of `{other}`"),
        }
    }

    /// Returns a procedure that tells whether a value has the type.
    fn test(ty: &SExpr, chosen: &Chosen) -> String {
        if let Some(name) = ty.symbol() {
            return match chosen.get(name).copied().unwrap_or(name) {
                "Int" => "int?",
                "Float" => "float?",
                "Number" => "number?",
                "String" => "string?",
                "Symbol" => "symbol?",
                "Bool" => "boolean?",
                "Void" => "void?",
                "Null" => "null?",
                "Any" => "(lambda (value) #t)",
                other => panic!("no test for `{other}`"),
            }
            .to_string();
        }
        match ty.call().expect("a type") {
            ("List", [item]) => format!("(lambda (value) (and (list? value) (every {} value)))", Self::test(item, chosen)),
            ("Pair", [first, second]) => format!("(lambda (value) (and (pair? value) ({} (car value)) ({} (cdr value))))", Self::test(first, chosen), Self::test(second, chosen)),
            ("Nullable", [inner]) => format!("(lambda (value) (or (nil? value) ({} value)))", Self::test(inner, chosen)),
            ("Vector", [item]) => format!("(lambda (value) (and (vector? value) (every {} (vector->list value))))", Self::test(item, chosen)),
            ("Box", [item]) => format!("(lambda (value) (and (box? value) ({} (unbox value))))", Self::test(item, chosen)),
            ("FrozenTable", [key, value]) => {
                format!("(lambda (value) (and (table-frozen? value) (every {} (table-keys value)) (every {} (table-values value))))", Self::test(key, chosen), Self::test(value, chosen))
            }
            ("Table", [key, value]) => {
                format!("(lambda (value) (and (table? value) (every {} (table-keys value)) (every {} (table-values value))))", Self::test(key, chosen), Self::test(value, chosen))
            }
            (other, _) => panic!("no test for `{other}`"),
        }
    }

    /// Returns some choices for the type variables. The variables get different types, so a mix-up shows.
    fn choices(vars: &[String]) -> Vec<Chosen> {
        let types = ["Int", "String", "Symbol"];
        let mut choices = Vec::new();
        for shift in 0..types.len() {
            choices.push(vars.iter().enumerate().map(|(index, var)| (var.clone(), types[(index + shift) % types.len()])).collect());
            if vars.is_empty() {
                break;
            }
        }
        choices
    }

    fn lists<'s>(types: impl Iterator<Item = &'s SExpr>, chosen: &Chosen) -> String {
        format!("(list {})", types.map(|ty| Self::of(ty, chosen)).collect::<Vec<_>>().join(" "))
    }
}

/// The definition files, with changes for the tests of these tests.
fn sources(changes: &[(&str, &str)]) -> Vec<String> {
    let mut sources: Vec<String> = Definitions::FILES.iter().map(|(_, source)| (*source).to_string()).collect();
    for (right, wrong) in changes {
        assert_eq!(sources.iter().map(|source| source.matches(right).count()).sum::<usize>(), 1, "{right}");
        for source in &mut sources {
            *source = source.replace(right, wrong);
        }
    }
    sources
}

/// Returns a module that compares everything in the files, and raises what it found.
fn comparison(sources: &[String]) -> String {
    let files = Files::read(sources);
    let mut definitions = Definitions::new();
    for source in sources {
        definitions.load(source).unwrap_or_else(|problem| panic!("{}", problem.message));
    }
    let mut code = PRELUDE.to_string();
    let mut checks = String::new();
    for form in &files.forms {
        match form.call().expect("a definition") {
            (kind @ ("total:" | "define:" | "coerce:"), [header, _, _, body]) => {
                let (name, header) = header.call().expect("a header");
                code += &format!("(define my/{name} {})\n", files.procedure(header, body));
                let library = match kind {
                    // Leaving out the conversion has to change nothing.
                    "coerce:" => "(lambda (value . converters) value)",
                    _ if HELPERS.contains(&name) => continue,
                    _ => files.library_name(name),
                };
                let params = Files::params(header);
                for chosen in Samples::choices(&Files::type_vars(header)) {
                    let samples = if kind == "coerce:" {
                        // The conversions of the parts change nothing either.
                        let parts = "(list (lambda (part) part)) ".repeat(params.len() - 1);
                        format!("(list {} {parts})", Samples::of(&params[0].1, &chosen))
                    } else {
                        Samples::lists(params.iter().map(|(_, ty)| ty), &chosen)
                    };
                    checks += &format!("(same! '|{name}| my/{name} {library} {samples})\n");
                }
            }
            ("narrow:", [test, result, header, _, _, body]) => {
                let (test, _) = test.call().expect("a test");
                let (name, header) = header.call().expect("a header");
                code += &format!("(define my/{name} {})\n", files.procedure(header, body));
                let (_, ty) = &Files::params(header)[0];
                for chosen in Samples::choices(&Files::type_vars(header)) {
                    checks += &format!(
                        "(same! '|{name}| (lambda (value) (if (eq? ({} value) {}) (my/{name} value) value)) (lambda (value) value) (list {}))\n",
                        files.library_name(test),
                        Files::text(result),
                        Samples::of(ty, &chosen)
                    );
                }
            }
            ("test:", [target, ty]) if target.call().is_some() => {
                let (name, header) = target.call().expect("a name");
                // This must not use the procedure that is compared, and it has to know each type that a file has here.
                let head = ty.call().map_or_else(|| ty.symbol().expect("a type"), |(head, _)| head);
                let expected = match head {
                    "Null" => "(eq? value '())",
                    "Pair" => "(if (eq? value '()) #f (not (eq? value #nil)))",
                    "List" => "(not (eq? value #nil))",
                    other => panic!("no way to tell what a `{other}` is among the samples"),
                };
                for chosen in Samples::choices(&Files::type_vars(header)) {
                    let samples = Samples::of(&Files::params(header)[0].1, &chosen);
                    checks += &format!("(for-each (lambda (value) (tests! '|{name}| {} value {expected})) {samples})\n", files.library_name(name));
                }
            }
            ("test:", [name, ty]) => {
                let name = Files::name(name);
                // The head of a type with parts says enough here.
                let ty = ty.call().map_or_else(|| Files::name(ty), |(head, _)| head.to_string());
                let mut found = false;
                for (value, own) in VALUES {
                    let expected = match ty.as_str() {
                        "Number" => matches!(*own, "Int" | "Float" | "Number"),
                        "List" => matches!(*own, "Null" | "List"),
                        "Pair" => matches!(*own, "Pair" | "List"),
                        ty => ty == *own,
                    };
                    found |= expected;
                    checks += &format!("(tests! '|{name}| {} {value} {})\n", files.library_name(&name), if expected { "#t" } else { "#f" });
                }
                assert!(found, "no value has the type `{ty}`");
            }
            ("primitive:", [name, ..]) => checks += &returns(&mut definitions, &files, &Files::name(name)),
            ("kernel:", [name, ..]) => {
                checks += &returns(&mut definitions, &files, &Files::name(name));
                checks += &computes(&mut definitions, &files, &Files::name(name));
            }
            ("primitive-each:", [name, types, ..]) => {
                for ty in &types.items().expect("the types")[1..] {
                    checks += &returns(&mut definitions, &files, &format!("{}/{}", Files::name(name), Files::name(ty).to_lowercase()));
                }
            }
            ("inline:", [target, body]) => {
                let (name, params) = target.call().expect("a name");
                let params: Vec<String> = params.iter().map(Files::name).collect();
                code += &format!("(define my/{name} (lambda ({}) {}))\n", params.join(" "), files.code(body));
                let samples = "(list '() 1 '(1) '(1 2) '(1 2 3 4 5) '((1 2) 3 (4 5)) '(((1 2) 3) (4 5)) '((((1) 2) 3) 4))";
                checks += &format!("(same! '|{name}| my/{name} {name} (list {samples}))\n");
            }
            _ => {}
        }
    }
    format!("{code}{checks}(error \"compared\" compared failures)")
}

/// Returns the check that a trusted procedure returns what its type says.
fn returns(definitions: &mut Definitions, files: &Files, name: &str) -> String {
    // A procedure with a rest parameter has a type for each number of arguments. Three show how it goes on, and more have too many combinations.
    let types = definitions.types_of(name);
    assert!(!types.is_empty(), "no type for `{name}`");
    types.iter().take(3).map(|ty| returns_type(files, name, ty)).collect()
}

fn returns_type(files: &Files, name: &str, ty: &str) -> String {
    let mut ty = SExpr::read_all(ty).expect("a type").remove(0);
    let mut vars = Vec::new();
    if let Some(("forall", [names, inner])) = ty.call() {
        vars = names.items().expect("names").iter().map(Files::name).collect();
        ty = inner.clone();
    }
    let (arrow, [params, result]) = ty.call().expect("a procedure") else { panic!("a procedure") };
    // A `=>` promises that there is always a result.
    let total = if arrow == "=>" {
        "#t"
    } else {
        "#f"
    };
    let mut checks = String::new();
    for chosen in Samples::choices(&vars) {
        let samples = Samples::lists(params.items().expect("the parameters").iter(), &chosen);
        checks += &format!("(returns! '|{name}| {} {total} {} {samples})\n", files.library_name(name), Samples::test(result, &chosen));
    }
    checks
}

/// Returns the checks that types compute with an operation of the kernel as the runtime does.
fn computes(definitions: &mut Definitions, files: &Files, name: &str) -> String {
    let numbers = ["0", "1", "2", "-3", "7", "4611686018427387903", "-4611686018427387904"];
    let mut checks = String::new();
    for first in numbers {
        for second in numbers {
            // The kernel computes with integers only.
            if let Some(value) = definitions.value_of(&format!("({name} {first} {second})")) {
                checks += &format!("(computes! '|{name}| (list {first} {second}) ({} {first} {second}) {value})\n", files.library_name(name));
            }
        }
    }
    assert!(!checks.is_empty() || !name.ends_with("/int"), "types cannot compute with `{name}`");
    checks
}

/// Runs the comparison, and returns the number of calls that were compared and what was different.
fn compare(changes: &[(&str, &str)]) -> (usize, String) {
    let module = comparison(&sources(changes));
    let asset = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../assets/ragwort_wasm_gc.wasm");
    static COMPILED: std::sync::OnceLock<Compiled> = std::sync::OnceLock::new();
    let compiled = COMPILED.get_or_init(|| {
        let asset = std::fs::read(asset).expect("the runtime asset: build it with scripts/build-wasm-gc.sh");
        Compiled::new(&asset).expect("the compiled runtime")
    });
    let mut session = Session::start(compiled).expect("a session");
    let report = session.add("comparison", "comparison.rg", &module).expect("a report");
    let Verdict::Wrong(problems) = &report.verdict else { panic!("{report}") };
    let message = &problems[0].message;
    let Some((_, found)) = message.split_once("compared: ") else {
        let line = problems[0].place.and_then(|(line, _)| module.lines().nth(line - 1));
        panic!("{message}\n{line:?}")
    };
    let (count, failures) = found.split_once(' ').expect("a number and a list");
    (count.parse().expect("a number"), failures.to_string())
}

#[test]
fn the_library_behaves_like_the_definitions() {
    let (compared, failures) = compare(&[]);
    assert_eq!(failures.lines().next(), Some("()"), "{failures}");
    assert!(compared > 2000, "only {compared} calls were compared");
}

/// The kernel accepts each of these mistakes, since the types are right.
#[test]
fn the_comparison_finds_mistakes_that_the_kernel_cannot_see() {
    let mistakes = [
        // Definitions that do something else
        ("(Cons x (append/two rest ys))", "(Cons x (append/two ys rest))", "append/two"),
        ("(foldr f start rest)", "(foldl f start rest)", "foldr"),
        ("(reverse-onto xs '())", "xs", "reverse"),
        ("(let ((first (f x))) (Cons first (map/one f rest)))", "(let ((others (map/one f rest))) (Cons (f x) others))", "map/one"),
        ("(if (= k 0) xs (list-tail", "(if (= k 1) xs (list-tail", "list-tail"),
        ("(total: (not [a] [x a]) -> Bool (if x #f #t))", "(total: (not [a] [x a]) -> Bool (if x #t #f))", "not"),
        // Conversions that change the value
        ("(Cons (first p.first) (rest p.second))", "(rest p.second)", "pair-as-list"),
        // Trusted types that are wrong
        ("(test: int? Int)", "(test: int? Number)", "int?"),
        ("(test: (list?/nullable [a] [xs (Nullable (List a))]) (List a))", "(test: (list?/nullable [a] [xs (Nullable (List a))]) (Pair a (List a)))", "list?/nullable"),
        ("(primitive: abs/number (-> (Number)", "(primitive: abs/number (=> (Number)", "abs/number"),
        ("(primitive: number->string (=> (Number) String))", "(primitive: number->string (=> (Number) Symbol))", "number->string"),
        ("(primitive-each: quotient [T Int Float Number] (-> (T T) T)", "(primitive-each: quotient [T Int Float Number] (=> (T T) T)", "quotient/int"),
        ("(primitive-each: min [T Int Float Number] (-> (T T) T)", "(primitive-each: min [T Int Float Number] (-> (T T) String)", "min/float"),
        ("(primitive: table-ref/table (forall (k v) (-> ((ReadTable k v) k) (Nullable v))))", "(primitive: table-ref/table (forall (k v) (-> ((ReadTable k v) k) v)))", "table-ref/table"),
        ("(primitive: table->list (forall (k v) (-> ((ReadTable k v)) (List (Pair k v)))))", "(primitive: table->list (forall (k v) (-> ((ReadTable k v)) (List (Pair v k)))))", "table->list"),
        ("(primitive: table (forall (k v) (-> (#:rest k v) (Table k v))))", "(primitive: table (forall (k v) (-> (#:rest k v) (Table v k))))", "table"),
        ("(primitive: vector (forall (a) (-> (#:rest a) (Vector a))))", "(primitive: vector (forall (a) (-> (#:rest a) (List a))))", "vector"),
        ("(primitive: vector-ref (forall (a) (-> ((ReadVector a) Int) a)))", "(primitive: vector-ref (forall (a) (=> ((ReadVector a) Int) a)))", "vector-ref"),
        ("(primitive: table-copy (forall (k v) (-> ((ReadTable k v)) (Table k v))))", "(primitive: table-copy (forall (k v) (-> ((ReadTable k v)) (FrozenTable k v))))", "table-copy"),
        ("(primitive: unbox (forall (a) (-> ((ReadBox a)) a)))", "(primitive: unbox (forall (a) (-> ((ReadBox a)) (Box a))))", "unbox"),
        ("(test: table?/any (Table Any Any))", "(test: table?/any (Box Any))", "table?/any"),
        // Types that would compute something else
        ("(kernel: -/int sub exact)", "(kernel: -/int add exact)", "-/int"),
        ("(kernel: </int less exact)", "(kernel: </int equal exact)", "</int"),
    ];
    // Each run has a runtime of its own.
    std::thread::scope(|scope| {
        for (right, wrong, name) in mistakes {
            scope.spawn(move || {
                let (_, failures) = compare(&[(right, wrong)]);
                assert!(failures.contains(&format!("({name} ")), "not found: {wrong}\n{failures}");
            });
        }
    });
}
