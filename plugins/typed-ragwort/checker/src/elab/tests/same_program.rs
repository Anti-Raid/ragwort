use ragwort_typekernel::{Count, Lit, NumOp, Prim, Store, Term, TermId};

use super::{Comparison, Done};
use crate::read;
use crate::elab::{DataForm, Definitions, Name};
use crate::term::Module;

/// Every form that the elaborator knows, with two parts of the same type wherever that is possible. The kernel cannot tell those apart.
const PROGRAMS: &[&str] = &[
    "(define: (f [x Any] [y Any]) -> Int (let* ((a (and (int? x) (int? y))) (ok (and a (< x y)))) (if ok (+ x y) 0)))",
    "(define (v) (values 1 2)) (define: (f [x Int] [y Int]) -> Any (list (call-with-values v (lambda (a . r) (list a r x))) (call-with-values v (lambda (a b . r) (list b a r y)))))",
    "(define (v) (values 1 2)) (define: (f) -> (List Any) (call-with-values v list))",
    "(define (v) (values 1 2)) (define (w) (values 1 2)) (define (g a b) a) (define (h a b) b) (define: (f) -> Any (list (call-with-values v g) (call-with-values w h)))",
    "(define: (two [a Int] [b Int]) -> (Values Int Int) (values b a)) (define: (f [x Int] [y Int]) -> (Values Int Int) (if (< x y) (dynamic-wind void (lambda () (two x y)) void) (call-with-values (lambda () (two y x)) values)))",
    "(define: (two [a Int] [b Int]) -> (Values Int Int) (values b a)) (define: (f [x Int] [y Int]) -> (Values Int Int) (let-values (((a b) (two x y)) ((c d) (values y x))) (set! c (- c a)) (values (- c d) b)))",
    "(define (two) (values 1 2)) (define: (f [b Bool] [x Int]) -> Int (let-values (((a b) (two)) ((c d e) (if b (values 1 x x) (values x 2 x)))) (if (int? a) (- a c) (if (int? b) (- b d) e))))",
    "(define: (two [a Int] [b Int]) -> (Values Int Int) (values b a)) (define: (f [g (-> () (Values Int Int))]) -> Int (- (call-with-values g -) (call-with-values (lambda () (two 1 2)) (lambda (a b) (- b a)))))",
    "(define: (f [g (-> () (Values Int Int Int))] [h (-> () (Values Int Int Int))]) -> Int (- (call-with-values g (lambda (a . r) (- a (car r)))) (call-with-values h (lambda (a . r) (- (cadr r) a)))))",
    "(define: (f [a (Nullable Bool)] [b (Nullable Bool)] [c Bool]) -> (Nullable Bool) (if (and (and c #nil) a) a (and a (and c b))))",
    "(define: (use [x Any]) -> Void (void)) (define: (f [n Int]) -> Void (let loop ((i 0) (j 1)) (if (< i n) (begin (use j) (use i) (loop j i)) (use 5))))",
    "(define: (g [x Int] [y Int]) -> Int (- x y)) (define: (f [a Int] [b Int]) -> Int (g (g a b) 7)) (f 1 2)",
    "(define: (f [a Bool] [b Bool] [c Bool]) -> Int (if (or (and a b) (not c)) 1 (if (if a b c) 2 3)))",
    "(define: (f [a Bool] [b Bool] [c Bool]) -> Bool (or (and a b) (if b c (not a))))",
    "(define: (f [a Float] [b Float]) -> Bool (if (< a b) (> a b) (if (<= a b) (>= a b 1.5) (= a (- b)))))",
    "(struct: P ([x Int] [y Int #:mutable])) (define: (f [p P] [q P]) -> P (set! p.y q.x) (P q.y p.x))",
    "(struct: P ([x Int])) (struct: Q ([x Int])) (define: (f [v Any]) -> Int (cond ((P? v) v.x) ((Q? v) v.x) ((int? v) v) ((string? v) (string-length v)) (else 0)))",
    "(define: [total Int] 0) (define: [other Int] 0) (define: (f [n Int]) -> Void (let loop ((i 0) (s n)) (if (< i n) (begin (set! total (+ total s)) (loop (+ i 1) i)) (void))) (set! other 5))",
    "(define: (f [x (Nullable Int)] [n Int]) -> Int (define (up [k Int]) -> Int (down (* k 2 3))) (define (down [k Int]) -> Int (if (< k n) (up k) k)) (let ((y (up n)) (z 4)) (set! n z) (if (nil? x) y (+ x z))))",
    "(define: (f [s Symbol] [t Symbol]) -> Any (f 'a 'b) (f t s) (string-append \"a\" \"b\") (let ((g (lambda ([x Any]) (x 1 2.5)))) (g #t)) 12345678901234567890)",
    "(define: (f [xs (List Int)] [ys (List Int)]) -> (List Int) (if (null? xs) (append ys xs) (if (pair? ys) (cons (car ys) (cdr xs)) (list (cadr xs) (car xs) (car (cddr xs))))))",
    "(define: (f [xs (List Int)] [ys (List Int)]) -> Int (foldl (the (-> (Int Int) Int) -) (foldl (lambda (x y) (+ y x)) 0 xs) (map (lambda (x y) (- x y)) (cons 1 ys) '(3 4 5))))",
    "(define: (f [p (Pair Int Int)] [q (Pair Int Int)]) -> (Pair Int Int) (let ((r (cons (car p) (cdr q)))) (if (< (car r) (cdr r)) (cons (cdr r) (car r)) '(1 . 2))))",
    "(define: (f [v Any] [w Any]) -> Any (cond ((list? v) (reverse v)) ((pair? w) (cdr w)) ((pair? v) (car v)) ((null? w) '(a (b c) ())) (else (list v w))))",
    // What only this elaborator knows
    "(struct: P ([x Int] [y Int])) (struct: Q ([p P] [r P])) (define: (g [r (Record [x Int] [y Int])] [s (Record [y Int])]) -> Int (- r.y s.y)) (define: (f [p P] [q Q]) -> Int (g p (P 1 2)) (g q.r q.p) (g (the (Record [x Int] [y Int]) p) p))",
    "(struct: P ([x Int] [y Int])) (struct: Q ([x Int])) (define: (f [v Any] [w P]) -> Int (match v ((P a b) (- b a)) ((Q a) (match w ((P a b) (- a b)))) (_ (match w (_ 3)))))",
    "(define: (ap [h (forall (a) (-> (a a) a))] [x Int] [y Int]) -> Int (h x y)) (define: (f) -> Int (- (ap (lambda (x y) y) 1 2) (ap (lambda (x y) x) 3 4)))",
    "(define: first (forall (a) (-> (a a) a)) (lambda (x y) x)) (define: (g [h (-> (Int Int) Int)] [k (-> (Int Int) Int)]) -> Int (h (k 1 2) 3)) (define: (f) -> Int (g first (the (-> (Int Int) Int) (lambda (x y) y))))",
    "(define: (f [a Int] [b Int] [c Int]) -> Bool (if (< a b c) (<= c b a) (not (> a b c))))",
    "(enum: E (A [x Int] [y Int]) (B [z Int]) C) (define: (f [e E] [o E]) -> Int (match e ((E:B z) z) ((E:A x y) (match o (E:C x) ((E:A a b) (- y b)) (_ x))) (_ 3)))",
    "(enum: E (A [x Int] [y Int]) (B [z Int])) (define: (f [e E] [v Any]) -> E (if (E:A? e) (E:B (- e.x e.y)) (if (E? v) v (match v ((E:B z) (E:A z e.z)) (_ e)))))",
    "(enum: E (A [x Int]) (B [y Int]) (C [z Int])) (define: (f [e E] [o E]) -> Int (if (E:A? e) e.x (if (E:B? o) o.y (if (E:B? e) (- e.y 1) (if (E:C? o) (- e.z o.z) (- o.x e.z))))))",
    "(define: (f [v (Vector Int)] [t (Table Symbol Int)] [w Any]) -> Any (let ((x t.a) (y (vector-ref v 0))) (begin (set! t.a y) (table-set! w (vector-length v) {'a x 'b y}) (if (nil? x) w.b (table-ref t 'c x)))))",
    "(enum: C #:symbols red green blue) (enum: D #:symbols green red) (define: (f [c C] [d D]) -> C (match c ('green 'red) ('red (match d ('red 'blue) (_ 'green))) (_ c)))",
    "(define: (f [x Int] [y Int] [z Int (- x y)] [w Int (- y z)]) -> Int (- w z)) (define: (g [a Int] [b Int]) -> Int (- (f a b) (f b a 3) (f b b a 4)))",
    "(define: (f [x Int] [y Int 1] . [r Int]) -> Int (foldl (lambda (a b) (- b a)) y r)) (define: (g [a Int] [b Int]) -> Int (- (f a) (f a b) (f b a 3 b)))",
    "(define: f (case-lambda (([x Int] [y Int]) -> Int (- x y)) (([x Int]) -> Int x) (([x Int] . [r Int]) -> Int (- x (length r))))) (define: (g [h (-> (Int Int) Int)] [a Int]) -> Int (h a 1)) (define: (k) -> Int (- (g f 3) (f 1 2 3)))",
    "(define: (g [h (-> (Int #:rest Int) Int)] [k (-> (Int #:rest Int) Int)]) -> (-> (Int #:opt Int) Int) (if (< (h 1 2) (k 3)) h k))",
    "(define: (g [x Int] [e Any]) -> Int (- x 1)) (define: (f [x Int] [y Int]) -> Int (rg/guard (e (if (int? e) (- e y) (rg/guard (d (g y d)) (g x e)))) (- (g x y) (g y x))))",
    "(define: (f [a (Effect Int Int)] [b (Effect Int Int)] [x Int]) -> Int (handle (- (perform a x) (perform b 2)) [(a v k) (k (- v x))] [(b w j) (- (j w) v2)])) (define: v2 Int 7)",
    "(define: (f [a (Effect Int Int)] [x Int]) -> Int (handle (- (perform a x) 1) [(a v k) (let ((other (effect/copy k))) (- (k v) (handle (other x) [(a w j) (effect/cancel j) (- w v)])))]))",
    "(define: (f [x Int]) -> Any (- 1 (rg/guard (e (begin (set! e x) (if (int? e) 2 3))) (let ((e x)) (- e 4)))))",
    "(define: (f [x (Nullable Int)] [y (Nullable Int)] [g (Nullable (-> (Int) Int))]) -> Any (if x (if g (g x) (- x 1)) (and y (- y 2))))",
    "(define: (f [x (Nullable Int)] [y (Nullable Int)]) -> Any (and (not (nil? x)) (or (nil? y) (< x y))))",
];

/// A wrong version of a part of a term.
struct Damage {
    store: Store,
    /// The parts of the term that run, each with the number of variables around it.
    steps: Vec<(TermId, u32)>,
    /// What each variable outside of the term is when the program runs: a library procedure, `cast` for a step that gives its argument, or a variable of the module.
    outer: Vec<String>,
    /// The constructor of an empty list, and the value that it has when the program runs.
    nil: String,
    null: String,
    /// The constructors of records, with the names of the fields.
    records: Vec<(String, Vec<String>)>,
    /// Whether all fields are parts of procedures, since the program has no structs or records. No program here has both.
    has_parts: bool,
    /// The data types of procedures with several numbers of arguments.
    procedures: Vec<u32>,
}

impl Definitions {
    fn outer_names(&self) -> Vec<String> {
        let mut outer: Vec<String> = (0..self.scope.depth).map(|level| format!("level{level}")).collect();
        for (name, found) in &self.names {
            if let Name::Variable(level) = found {
                // All alternatives, such as `car/list` and `car/pair`, are one procedure.
                outer[*level as usize] = name.rsplit_once('/').map_or(name.as_str(), |(procedure, _)| procedure).to_string();
            }
        }
        for coercion in &self.coercions {
            outer[coercion.total as usize] = "cast".to_string();
            if let Some(level) = coercion.program {
                outer[level as usize] = "cast".to_string();
            }
        }
        for narrow in &self.narrows {
            outer[narrow.level as usize] = "cast".to_string();
        }
        for known in &self.variant_tests {
            if let Some(last) = known.last {
                outer[last as usize] = "cast".to_string();
            }
        }
        outer
    }
}

impl Damage {
    fn new(definitions: &Definitions) -> Self {
        let Some(Name::Constructor { data, ctor }) = definitions.names.get("'()") else { panic!("no empty list") };
        let mut records = Vec::new();
        for (number, data) in (0..).zip(&definitions.data) {
            if data.form == DataForm::Record {
                records.push((format!("{:?}", Term::Ctor(number, 0)).to_lowercase(), data.variants[0].fields.clone()));
            }
        }
        Self {
            store: definitions.kernel.store.clone(),
            steps: Vec::new(),
            outer: definitions.outer_names(),
            nil: format!("{:?}", Term::Ctor(*data, *ctor)).to_lowercase(),
            null: format!("{:?}", Lit::Other(definitions.null_base(), 0)),
            records,
            has_parts: !definitions.data.iter().any(|data| data.form.is_table()),
            procedures: (0..).zip(&definitions.data).filter(|(_, data)| data.form == DataForm::Clauses).map(|(number, _)| number).collect(),
        }
    }

    /// Adds the steps that run inside of `term`.
    fn visit(&mut self, term: TermId, depth: u32) {
        if self.steps.contains(&(term, depth)) {
            return;
        }
        if !matches!(self.store.get(term), Term::Arg(..) | Term::Done | Term::Case(..) | Term::Arm(..) | Term::Lam(..) | Term::Body(..)) {
            self.steps.push((term, depth));
        }
        for (index, (part, below)) in self.store.get(term).parts().iter().enumerate() {
            if Self::runs(self.store.get(term), index) {
                self.visit(part, depth + below);
            }
        }
    }

    /// Returns whether a part of a term exists when the program runs.
    fn runs(term: Term, index: usize) -> bool {
        match term {
            // A proof with a name
            Term::Let(Count::Erased, ..) => index == 2,
            Term::The(..) | Term::Up(..) | Term::Lam(..) | Term::Let(..) | Term::LetRun(..) | Term::LetRec(..) | Term::Declare(..) => index > 0,
            Term::Down(..) => index == 1,
            Term::Ite(..) => matches!(index, 0 | 2 | 4),
            Term::Arg(Count::Erased, ..) => index == 1,
            // The others are the types of the request and the continuation.
            Term::Arm(..) => matches!(index, 0 | 3 | 4),
            _ => true,
        }
    }

    /// Returns other terms for the place of `term`.
    fn wrong(&mut self, term: TermId, depth: u32) -> Vec<TermId> {
        let mut made = Vec::new();
        match self.store.get(term) {
            Term::Lit(Lit::Bool(value)) => made.push(Term::Lit(Lit::Bool(!value))),
            Term::Lit(_) => made.push(Term::Lit(Lit::Int(99))),
            Term::Var(index) => {
                made.push(Term::Var(index + 1));
                if index > 0 {
                    made.push(Term::Var(index - 1));
                }
            }
            Term::Prim(Prim::Arith(operation, row)) => {
                let other = match operation {
                    NumOp::Less => NumOp::Equal,
                    NumOp::Sub => NumOp::Add,
                    _ => NumOp::Sub,
                };
                made.push(Term::Prim(Prim::Arith(other, row)));
            }
            Term::Field(index, value) => made.push(Term::Field(index + 1, value)),
            Term::SetField(index, value, new) => {
                made.push(Term::SetField(index + 1, value, new));
                made.push(Term::SetField(index, new, value));
            }
            Term::Ctor(data, ctor) => made.push(Term::Ctor(data + 1, ctor)),
            Term::IsData(data) => made.push(Term::IsData(data + 1)),
            Term::Ite(test, yes, then, no, other) => made.push(Term::Ite(test, yes, other, no, then)),
            Term::Assign(variable, value) => made.push(Term::Assign(value, variable)),
            Term::App(mode, function, arguments) => {
                for wrong in self.wrong_arguments(arguments) {
                    made.push(Term::App(mode, function, wrong));
                }
            }
            Term::AppAny(function, arguments) => {
                for wrong in self.wrong_arguments(arguments) {
                    made.push(Term::AppAny(function, wrong));
                }
            }
            Term::Handle(body, arms) => {
                if let Term::Arm(.., rest) = self.store.get(arms) {
                    made.push(Term::Handle(body, rest));
                }
            }
            Term::LetRun(count, assigned, ty, value, body) => made.push(Term::LetRun(count, !assigned, ty, value, body)),
            _ => {}
        }
        let mut terms: Vec<TermId> = made.into_iter().map(|term| self.store.add(term).expect("a term")).collect();
        // Any other step in its place is wrong too, and so is the program without this step.
        for index in 0..self.steps.len() {
            let (other, other_depth) = self.steps[index];
            if other_depth <= depth {
                terms.push(self.store.shift(other, depth - other_depth).expect("a term"));
            }
        }
        for (part, below) in self.store.get(term).parts().iter() {
            if below > 0
                && let Some(lowered) = self.store.lower(part).expect("a term")
            {
                terms.push(lowered);
            }
        }
        terms
    }

    /// Returns the arguments with two exchanged, with one missing, and with one repeated.
    fn wrong_arguments(&mut self, arguments: TermId) -> Vec<TermId> {
        let (mut list, mut rest) = (Vec::new(), arguments);
        while let Term::Arg(count, argument, next) = self.store.get(rest) {
            list.push((count, argument));
            rest = next;
        }
        let mut wrong = Vec::new();
        let runs: Vec<usize> = (0..list.len()).filter(|index| list[*index].0 != Count::Erased).collect();
        for pair in runs.windows(2) {
            let mut other = list.clone();
            other.swap(pair[0], pair[1]);
            wrong.push(other);
        }
        if let Some(last) = runs.last() {
            let mut other = list.clone();
            wrong.push([other.clone(), vec![other[*last]]].concat());
            other.remove(*last);
            wrong.push(other);
        }
        let mut made = Vec::with_capacity(wrong.len());
        for arguments in wrong {
            let mut rest = self.store.done();
            for (count, argument) in arguments.into_iter().rev() {
                rest = self.store.add(Term::Arg(count, argument, rest)).expect("a term");
            }
            made.push(rest);
        }
        made
    }

    /// Shows what a term does when it runs. This shares no code with the comparison. `names` has the variables around the term, and nothing for a type or a proof. The
    /// call of a procedure without parameters that a variable holds is shown as its body.
    fn text(&self, term: TermId, names: &mut Vec<String>) -> String {
        let whole = self.store.get(term);
        match whole {
            Term::The(_, inner) | Term::Up(_, inner) | Term::Down(_, inner, _) => return self.text(inner, names),
            // A part of a procedure is the procedure itself.
            Term::Field(_, inner) if self.has_parts => return self.text(inner, names),
            Term::Var(index) => {
                return match names.len().checked_sub(1 + index as usize) {
                    Some(position) => names[position].trim_start_matches('=').to_string(),
                    None => match self.outer.len().checked_sub(1 + index as usize - names.len()) {
                        Some(level) => self.outer[level].clone(),
                        None => "nothing".to_string(),
                    },
                };
            }
            Term::App(_, function, arguments) | Term::AppAny(function, arguments) => {
                let function = self.text(function, names);
                if function == "cast" {
                    return self.first_argument(arguments, names);
                }
                let arguments = self.text(arguments, names);
                if let Some(value) = self.same_value(&function, &arguments) {
                    return value;
                }
                return match function.strip_prefix("(body ") {
                    Some(branch) if arguments == "done" => branch.to_string(),
                    _ => format!("(call {function} {arguments})"),
                };
            }
            Term::Let(Count::Erased, _, _, body) => {
                names.push("erased".to_string());
                let body = self.text(body, names);
                names.pop();
                return body;
            }
            Term::Let(_, _, value, body) | Term::LetRun(_, false, _, value, body) if matches!(self.store.get(value), Term::Body(..)) => {
                let value = self.text(value, names);
                // This is no variable of its own, so it is not counted.
                names.push(format!("={value}"));
                let body = self.text(body, names);
                names.pop();
                return body;
            }
            // Each of these fields is immutable, so it does not matter when it is read. The same goes for a variable that never changes.
            Term::Let(_, _, value, body) | Term::LetRun(_, false, _, value, body) if Self::is_fixed(&self.text(value, names)) => {
                let value = self.text(value, names);
                // This is no variable of its own, so it is not counted.
                names.push(format!("={value}"));
                let body = self.text(body, names);
                names.pop();
                return body;
            }
            // A procedure that is read from a variable once, and then called with the same arguments.
            Term::LetRun(_, false, _, value, body) if self.is_call_of_own(body) => return self.text(value, names),
            // `(if x y #f)` and `(if x y x)` are the same for a `Bool`. The comparison knows the types, and this does not.
            Term::Ite(test, _, then, _, other) if let Term::Var(index) = self.store.get(test) => {
                let test = self.text(test, names);
                let mut shown = format!("(if {test}");
                for (branch, outcome) in [(then, true), (other, false)] {
                    names.push("nothing".to_string());
                    let mut value = branch;
                    while let Term::The(_, inner) | Term::Up(_, inner) | Term::Down(_, inner, _) = self.store.get(value) {
                        value = inner;
                    }
                    let is_test = self.store.get(value) == Term::Var(index + 1) || self.store.get(value) == Term::Lit(Lit::Bool(outcome));
                    shown += " ";
                    shown += &if is_test {
                        test.clone()
                    } else {
                        self.text(branch, names)
                    };
                    names.pop();
                }
                return shown;
            }
            // A `match` on a struct that never changes only reads its fields.
            Term::Match(_, value, cases)
                if let Term::Case(arm, rest) = self.store.get(cases)
                    && matches!(self.store.get(rest), Term::Done)
                    && let value = self.text(value, names)
                    && Self::is_fixed(&value) =>
            {
                let outside = names.len();
                let mut rest = arm;
                while let Term::Lam(count, _, next) = self.store.get(rest) {
                    names.push(if count == Count::Erased {
                        "erased".to_string()
                    } else {
                        format!("=(field{} {value}", names.len() - outside)
                    });
                    rest = next;
                }
                let Term::Body(_, body) = self.store.get(rest) else { panic!("an arm") };
                let body = self.text(body, names);
                names.truncate(outside);
                return body;
            }
            Term::Body(_, inner) => return format!("(body {}", self.text(inner, names)),
            Term::Arg(Count::Erased, _, rest) => return self.text(rest, names),
            _ => {}
        }
        let mut shown = match whole {
            Term::Lit(literal) => format!("{literal:?}"),
            Term::Prim(prim) => format!("{prim:?}"),
            Term::Ctor(..) | Term::IsData(_) | Term::Done => format!("{whole:?}").to_lowercase(),
            Term::Field(index, _) | Term::SetField(index, ..) => format!("(field{index}"),
            Term::LetRun(_, true, ..) => "(assigned".to_string(),
            Term::LetRun(..) | Term::Let(..) => "(let".to_string(),
            // The number of parameters says enough, so a proof is no part of the text.
            Term::Lam(count, ..) => format!("(lambda{}", if count == Count::Erased { "-erased" } else { "" }),
            _ => format!("({:?}", std::mem::discriminant(&whole)),
        };
        for (index, (part, below)) in whole.parts().iter().enumerate() {
            if !Self::runs(whole, index) {
                continue;
            }
            for _ in 0..below {
                // Only the variables that exist when the program runs are counted.
                let count = names.iter().filter(|name| name.starts_with('v')).count();
                names.push(if matches!(whole, Term::Ite(..) | Term::Lam(Count::Erased, ..)) {
                    "erased".to_string()
                } else if matches!(whole, Term::LetRun(_, true, ..) | Term::LetRec(..) | Term::Declare(..)) {
                    // This one can change.
                    format!("v{count}!")
                } else {
                    format!("v{count}")
                });
            }
            shown += " ";
            shown += &self.text(part, names);
            // `(let ((x value)) x)` is the value, also if the body changes its type.
            if index == 2
                && matches!(whole, Term::Let(..) | Term::LetRun(_, false, ..))
                && shown.ends_with(&format!(" {}", names[names.len() - 1]))
                && self.text(part, names) == names[names.len() - 1]
            {
                names.pop();
                let Some((value, _)) = whole.parts().iter().nth(1) else { return shown };
                return self.text(value, names);
            }
            names.truncate(names.len() - below as usize);
        }
        shown
    }

    fn is_fixed(text: &str) -> bool {
        text.starts_with("(field") || (text.starts_with('v') && text[1..].bytes().all(|letter| letter.is_ascii_digit()))
    }

    /// Returns what a list or a record is when the program runs, if it is right.
    fn same_value(&self, function: &str, arguments: &str) -> Option<String> {
        if function == self.nil {
            return Some(self.null.clone());
        }
        let fields = &self.records.iter().find(|(record, _)| record == function)?.1;
        // In the programs here, `x` is always the first field of a struct and `y` the second one.
        let mut rest = arguments;
        let mut whole = None;
        for field in fields {
            let index = usize::from(field == "y");
            rest = rest.split_once(&format!("(field{index} "))?.1;
            let (value, next) = rest.split_once(" (Disc").unwrap_or((rest, ""));
            let value = value.trim_end_matches(" done").to_string();
            rest = next;
            if whole.is_some_and(|whole| whole != value) {
                return None;
            }
            whole = Some(value);
        }
        whole
    }

    /// Returns whether `term` has the parts of a procedure and `wrong` is that procedure, which is the same when the program runs.
    fn is_its_procedure(&self, term: TermId, wrong: TermId) -> bool {
        let Term::App(_, function, _) = self.store.get(term) else { return false };
        let (Term::Ctor(data, _), Term::Var(index)) = (self.store.get(function), self.store.get(wrong)) else { return false };
        if !self.procedures.contains(&data) {
            return false;
        }
        let mut used = Vec::new();
        self.add_used(term, 0, &mut used);
        used.iter().all(|found| *found == index)
    }

    /// Adds the variables outside of `term` that it reads when it runs.
    fn add_used(&self, term: TermId, depth: u32, used: &mut Vec<u32>) {
        let whole = self.store.get(term);
        if let Term::Var(index) = whole {
            used.extend(index.checked_sub(depth));
        }
        for (index, (part, below)) in whole.parts().iter().enumerate() {
            if Self::runs(whole, index) {
                self.add_used(part, depth + below, used);
            }
        }
    }

    /// Returns whether `term` is a procedure that calls the variable around it with its own parameters.
    fn is_call_of_own(&self, term: TermId) -> bool {
        let (mut rest, mut count) = (term, 0);
        while let Term::Lam(_, _, next) = self.store.get(rest) {
            rest = next;
            count += 1;
        }
        let Term::Body(_, body) = self.store.get(rest) else { return false };
        let Term::App(_, function, arguments) = self.store.get(body) else { return false };
        let mut same = self.store.get(function) == Term::Var(count);
        let mut rest = arguments;
        while let Term::Arg(kind, argument, next) = self.store.get(rest) {
            if kind != Count::Erased {
                same &= count > 0 && self.store.get(argument) == Term::Var(count - 1);
                count = count.saturating_sub(1);
            }
            rest = next;
        }
        same && count == 0
    }

    fn first_argument(&self, arguments: TermId, names: &mut Vec<String>) -> String {
        match self.store.get(arguments) {
            Term::Arg(Count::Erased, _, rest) => self.first_argument(rest, names),
            Term::Arg(_, argument, _) => self.text(argument, names),
            _ => "nothing".to_string(),
        }
    }

    /// Returns `term` with `wrong` in the place of `step`, wherever that is below `depth` variables.
    fn replaced(&mut self, term: TermId, here: u32, step: TermId, depth: u32, wrong: TermId) -> TermId {
        if term == step && here == depth {
            return wrong;
        }
        let whole = self.store.get(term);
        let mut parts = [self.store.done(); 5];
        for (index, (part, below)) in whole.parts().iter().enumerate() {
            parts[index] = if Self::runs(whole, index) {
                self.replaced(part, here + below, step, depth, wrong)
            } else {
                part
            };
        }
        self.store.add(whole.with_parts(parts)).expect("a term")
    }
}

/// Returns the definitions after the kernel accepted `module`, and its terms.
fn accepted(standard: &Definitions, module: &Module, source: &str) -> (Definitions, Vec<Done>) {
    let mut definitions = standard.clone();
    let done = definitions.accept(module).unwrap_or_else(|problems| panic!("{source}\n{problems}"));
    (definitions, done)
}

/// Damages each step of each program in many ways. The comparison has to notice, whether or not the types are still right.
#[test]
fn every_damaged_step_is_noticed() {
    let standard = Definitions::standard().expect("the definition files");
    let mut count = 0;
    for source in PROGRAMS {
        let module = read(source, &standard).unwrap_or_else(|problems| panic!("{source}\n{problems}"));
        let (mut definitions, done) = accepted(&standard, &module, source);
        if let Err(problem) = definitions.check_same(&module, &done) {
            panic!("{source}\n{}", problem.message);
        }
        for (index, item) in done.iter().enumerate() {
            let mut damage = Damage::new(&definitions);
            damage.visit(item.term, 0);
            let right = damage.text(item.term, &mut Vec::new());
            for position in 0..damage.steps.len() {
                let (step, depth) = damage.steps[position];
                for wrong in damage.wrong(step, depth) {
                    let term = damage.replaced(item.term, 0, step, depth, wrong);
                    let shown = damage.text(term, &mut Vec::new());
                    if shown == right || damage.is_its_procedure(step, wrong) {
                        continue;
                    }
                    let mut other = done.clone();
                    other[index] = Done { item: item.item, term };
                    std::mem::swap(&mut definitions.kernel.store, &mut damage.store);
                    let result = Comparison::new(&mut definitions, &module).expect("a comparison").check(&other);
                    std::mem::swap(&mut definitions.kernel.store, &mut damage.store);
                    assert!(result.is_err(), "nobody noticed this change of {source}\n{right}\n{shown}");
                    count += 1;
                }
            }
        }
    }
    assert!(count > 15_000, "only {count} damaged programs");
}

/// An item that is missing, and one that another item has.
#[test]
fn items_are_compared_in_order() {
    let standard = Definitions::standard().expect("the definition files");
    let source = "(define: (f [x Int] [y Int]) -> Int (- x y)) (define: (g [x Int] [y Int]) -> Int (- y x)) (f 1 2)";
    let module = read(source, &standard).expect("a module");
    let (mut definitions, done) = accepted(&standard, &module, source);
    let [first, second, third] = *done.as_slice() else { panic!("three items") };
    assert!(definitions.check_same(&module, &done).is_ok());
    for wrong in [
        vec![first, second],
        vec![second, third],
        vec![Done { item: 0, term: second.term }, Done { item: 1, term: first.term }, third],
        vec![first, second, third, third],
    ] {
        assert!(definitions.check_same(&module, &wrong).is_err());
    }
}

/// Tests with many parts and long constants take few steps.
#[test]
fn large_programs_are_compared_fast() {
    let standard = Definitions::standard().expect("the definition files");
    let mut tests = "a".to_string();
    for index in 0..60 {
        tests = format!("({} (not {tests}) {})", ["and", "or"][index % 2], ["a", "b"][index % 2]);
    }
    for source in [
        format!("(define: (f [a Bool] [b Bool]) -> Int (if {tests} 1 2))"),
        format!("(define: (f [a Bool] [b Bool]) -> Bool {tests})"),
        format!("(define: (f) -> (List Int) '({}))", "7 ".repeat(5_000)),
        format!("(define: (f [a Int]) -> Int (+ {}))", "a ".repeat(200)),
    ] {
        let module = read(&source, &standard).expect("a module");
        let (mut definitions, done) = accepted(&standard, &module, &source);
        if let Err(problem) = definitions.check_same(&module, &done) {
            panic!("{}\n{source}", problem.message);
        }
    }
}
