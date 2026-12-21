//! Simplifies `if` in cp0: picks the branch whose test the facts decide, and learns facts from a test for each branch.

use super::*;

impl<'s, 'd, 'gc> Cp0<'_, '_, 's, 'd, 'gc> {
    /// Rewrites `eq?`/`eqv?`/`equal?` or `memq`/`memv`/`member` tests against `(type-of x)` into
    /// direct kind predicates (only valid in boolean test position since `member` returns a sublist):
    ///
    /// ```text
    /// (let ((t (type-of x))) (if (eq? t 'pair) ...))            =>   (if (pair? x) ...)
    /// (let ((t (type-of x))) (if (member t '(pair null)) ...))  =>   (if (kind-in? x <pair and null>) ...)
    /// ```
    pub(super) fn kind_named(&mut self, intrinsic: Intrinsic, args: Span<'d, Id<'d>>) -> Option<Id<'d>> {
        let mc = self.mc;
        let &[first, second] = &self.out[args] else { return None };
        let (name, constant, listed) = match (intrinsic, self.out[first], self.out[second]) {
            (Intrinsic::Eq | Intrinsic::Eqv | Intrinsic::Equal, _, Node::Quote(constant)) => (first, constant, false),
            (Intrinsic::Eq | Intrinsic::Eqv | Intrinsic::Equal, Node::Quote(constant), _) => (second, constant, false),
            (Intrinsic::Memq | Intrinsic::Memv | Intrinsic::Member, _, Node::Quote(list)) => (first, list, true),
            _ => return None,
        };
        // The name is a variable bound to `(type-of x)`, or that call itself with a variable.
        let subject = match self.out[name] {
            Node::Ref(var) => *self.known_kinds.get(&var)?,
            Node::Intrinsic(Prim::Intrinsic(Intrinsic::TypeOf), named) => match self.out[named] {
                [named] => match self.out[named] {
                    Node::Ref(subject) if !self.assigned.contains(&subject) => subject,
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        };
        let mut kinds = Kinds::NONE;
        if listed {
            let pairs = ragwort_common_types::pair::Pairs::new(mc);
            pairs.list_len(constant)?;
            for element in pairs.elements(constant) {
                kinds = kinds.or(Self::kind_named_by(mc, element));
            }
        } else {
            kinds = Self::kind_named_by(mc, constant);
        }
        if kinds.is_empty() {
            return Some(self.truth(false));
        }
        let reference = self.out.add(Node::Ref(subject));
        match Intrinsic::predicate_for(kinds) {
            Some(predicate) => Some(self.opt_intrinsic(Prim::Intrinsic(predicate), vec![reference])),
            None => {
                let set = self.quote(Value::fixnum(kinds.bits())?);
                Some(self.make(Prim::Intrinsic(Intrinsic::IsKindIn), vec![reference, set]))
            }
        }
    }

    /// Collapses an `or`-chain (`(let ((t a)) (if t t b))`) of kind predicates on the same unassigned
    /// variable into a single predicate or `kind-in?` bitmask check:
    ///
    /// ```text
    /// (or (null? x) (pair? x))   =>   (kind-in? x <null and pair>)
    /// ```
    pub(super) fn kinds_joined(&mut self, test: Id<'d>) -> Option<Id<'d>> {
        let mut subject = None;
        let mut kinds = Kinds::NONE;
        let mut at = test;
        loop {
            let (single, rest) = match self.out[at] {
                Node::Let(binds, body) => {
                    let &[Bind::Val(temp, first)] = &self.out[binds] else { return None };
                    let Node::If(tested, then, other) = self.out[body] else { return None };
                    let same = matches!((self.out[tested], self.out[then]), (Node::Ref(tested), Node::Ref(then)) if tested == temp && then == temp);
                    if !same {
                        return None;
                    }
                    (first, Some(other))
                }
                _ => (at, None),
            };
            let Node::Intrinsic(Prim::Intrinsic(intrinsic), args) = self.out[single] else { return None };
            let (value, tested) = match (intrinsic, &self.out[args]) {
                (Intrinsic::IsKindIn, &[value, set]) => {
                    let Node::Quote(set) = self.out[set] else { return None };
                    (value, Kinds::from_bits(set.as_fixnum()?)?)
                }
                (predicate, &[value]) => (value, predicate.tested_by()?),
                _ => return None,
            };
            let Node::Ref(var) = self.out[value] else { return None };
            if self.assigned.contains(&var) || subject.is_some_and(|subject| subject != var) {
                return None;
            }
            subject = Some(var);
            kinds = kinds.or(tested);
            match rest {
                Some(next) => at = next,
                None => break,
            }
        }
        let reference = self.out.add(Node::Ref(subject?));
        match Intrinsic::predicate_for(kinds) {
            Some(predicate) => Some(self.opt_intrinsic(Prim::Intrinsic(predicate), vec![reference])),
            None => {
                let set = self.quote(Value::fixnum(kinds.bits())?);
                Some(self.make(Prim::Intrinsic(Intrinsic::IsKindIn), vec![reference, set]))
            }
        }
    }

    /// Constructs an `If` node from optimized test and branches, eliminating the condition if both branches evaluate to the same constant or variable.
    pub(super) fn branches(&mut self, test: Id<'d>, consequent: Id<'d>, other: Id<'d>) -> Id<'d> {
        let same = match (self.out[consequent], self.out[other]) {
            (Node::Quote(left), Node::Quote(right)) => left == right,
            (Node::Ref(left), Node::Ref(right)) => left == right,
            _ => false,
        };
        if same {
            self.seq(test, consequent)
        } else {
            self.out.add(Node::If(test, consequent, other))
        }
    }

    /// Simplifies `(if test then other)` given an already-optimized `test` expression, folding branches or recording dominating branch facts.
    pub(super) fn simplify_if(&mut self, mut test: Id<'d>, mut consequent: usize, mut other: usize, then: &mut Vec<Task<'s, 'd, 'gc>>) {
        if !self.passes.contains(Cp0Passes::BRANCHES) {
            return then.extend([Task::Arm(consequent), Task::Arm(other), Task::If(test)]);
        }
        // Post-processing tasks to apply to the constructed `if` expression, scheduled in reverse order.
        let mut after = Vec::new();
        loop {
            let node = self.out[test];
            // Rewrite `(eq? (type-of x) 'kind)` and `(member (type-of x) '(...))` in test position to direct kind checks.
            if let Node::Intrinsic(Prim::Intrinsic(intrinsic), args) = node
                && let Some(kind_test) = self.kind_named(intrinsic, args)
            {
                test = kind_test;
                continue;
            }
            // Collapse an `or`-chain of kind predicates on one variable into a single kind check.
            if let Node::Let(..) = node
                && let Some(kind_test) = self.kinds_joined(test)
            {
                test = kind_test;
                continue;
            }
            match node {
                // Constant condition folding: `(if <false-const> then other) -> other` and `(if <truthy-const> then other) -> then`.
                Node::Quote(value) => {
                    let taken = if value.is_false() {
                        other
                    } else {
                        consequent
                    };
                    then.push(Task::Arm(taken))
                }
                // Variable known to be truthy along the current dominating branch: folds directly to the `then` branch.
                Node::Ref(var) if self.truthy_vars.contains(&var) => then.push(Task::Arm(consequent)),
                // Variable known to be false along the current dominating branch: folds directly to the `other` branch.
                Node::Ref(var) if self.falsy_vars.contains(&var) => then.push(Task::Arm(other)),
                // Statically known non-false expression: sequences the test for side effects and selects the `then` branch.
                _ if self.out.is_always_truthy(test) => then.extend([Task::Arm(consequent), Task::Then(test)]),
                // Inverts branches for logical negation: `(if (not x) then other) -> (if x other then)`.
                Node::Intrinsic(Prim::Intrinsic(Intrinsic::Not), args) if self.out[args].len() == 1 => {
                    test = self.out[args][0];
                    std::mem::swap(&mut consequent, &mut other);
                    continue;
                }
                // Hoists effect prefix: `(if (seq a b) then other) -> (seq a (if b then other))`.
                Node::Seq(first, second) => {
                    after.push(Task::Then(first));
                    test = second;
                    continue;
                }
                // Normalize `(and a b)` in test position: `(if (let ((t a)) (if t b t)) then other) -> (if a (if b then other) other)` when `t` has no other uses and `other` is copyable.
                // Any other `other` is moved into a join that both branches call (see [`Cp0::split_other`]).
                Node::Let(binds, body)
                    if let [Bind::Val(temp, init)] = self.out[binds]
                        && let Node::If(inner_test, inner_then, inner_else) = self.out[body]
                        && matches!((self.out[inner_test], self.out[inner_else]), (Node::Ref(tested), Node::Ref(given)) if tested == temp && given == temp)
                        && self.uses.get(&temp).is_some_and(|uses| uses.total == 2)
                        && !self.assigned.contains(&temp)
                        // The count is of the source. A variable that was bound to `temp` there is `temp` itself by now.
                        && self.free_of(inner_then, temp)
                        && self.splittable(other) =>
                {
                    let (split, copy) = self.split_other(other, then);
                    self.arms.push(Arm::If(inner_then, consequent, copy));
                    consequent = self.arms.len() - 1;
                    test = init;
                    other = split.arm();
                    if let Split::Joined(join) = split {
                        return self.joined(join, test, consequent, other, then, after);
                    }
                    continue;
                }
                // Normalizes short-circuit conjunction in test position:
                // `(if (if a b <false>) then other) -> (if a (if b then other) other)`, copying `other` when it is a duplicate-safe expression (constant or variable) and joining it otherwise.
                // `<false>` is a false constant, or `a` itself when `a` is an unassigned variable. In the else branch of the inner `if`, `a` is known to be false.
                Node::If(inner_test, inner_then, inner_else)
                    if (matches!(self.out[inner_else], Node::Quote(value) if value.is_false())
                        || matches!((self.out[inner_test], self.out[inner_else]), (Node::Ref(tested), Node::Ref(given)) if tested == given && !self.assigned.contains(&tested)))
                        && self.splittable(other) =>
                {
                    let (split, copy) = self.split_other(other, then);
                    self.arms.push(Arm::If(inner_then, consequent, copy));
                    consequent = self.arms.len() - 1;
                    test = inner_test;
                    other = split.arm();
                    if let Split::Joined(join) = split {
                        return self.joined(join, test, consequent, other, then, after);
                    }
                    continue;
                }
                // Record dominating truthiness of `v` (`other` knows `v` is falsy, though not which false value).
                Node::Ref(var) if !self.assigned.contains(&var) => {
                    let newly = self.truthy_vars.insert(var);
                    then.extend([Task::Arm(consequent), Task::VarElse { v: var, newly, other, test }]);
                }
                // Records struct type test outcomes: in `then`, the subject is an instance of the struct type; in `other`, it is not.
                Node::Intrinsic(..) if let Some((subject, kind)) = self.struct_test(test) => {
                    let truthy = match subject {
                        Subject::Local(var) => if self.truthy_vars.insert(var) {
                            Some(var)
                        } else {
                            None
                        },
                        Subject::Slot(_) => None,
                    };
                    then.extend([Task::ArmOf(consequent, subject, kind, true), Task::DerivedElse { truthy, subject, kind, other, test }]);
                }
                // Records dominating type-predicate outcomes: in `then`, `(pred, v)` holds true; in `other`, it holds false.
                Node::Intrinsic(Prim::Intrinsic(pred), args)
                    if self.out[args].len() == 1
                        && pred.is_type_predicate()
                        && matches!(self.out[self.out[args][0]], Node::Ref(var) if !self.assigned.contains(&var)) =>
                {
                    let Node::Ref(var) = self.out[self.out[args][0]] else { unreachable!() };
                    let prev_fact = self.pred_facts.insert((pred, var), true);
                    let newly = !matches!(pred, Intrinsic::IsBoolean | Intrinsic::IsNil | Intrinsic::IsNone) && self.truthy_vars.insert(var);
                    let prev_subst = match pred.sole_value() {
                        Some(value) => self.subst.insert(var, Subst::Quote(value)),
                        None => None,
                    };
                    then.extend([Task::Arm(consequent), Task::PredElse { pred, v: var, newly, prev_subst, prev_fact, other, test }]);
                }
                _ => then.extend([Task::Arm(consequent), Task::Arm(other), Task::If(test)]),
            }
            break;
        }
        then.extend(after.into_iter().rev());
    }

    /// Returns whether the `else` arm `other` can be split into two arms by [`Cp0::split_other`]: any arm but a nested `if`.
    fn splittable(&self, other: usize) -> bool {
        !matches!(self.arms[other], Arm::If(..))
    }

    /// Splits the `else` arm `other` into two arms that run the same code, one for each `if` of a normalized `and`. Returns how it was
    /// split, with the arm to use in place of `other`, and its twin.
    ///
    /// A constant or a variable is copied. A join call is called again. Any other expression moves into a join, a function of no
    /// parameters that both arms call: `(let ((j (lambda () other))) (if a (if b then (j)) (j)))`. The tasks that build the join go
    /// to `then` here; the caller finishes with [`Cp0::joined`].
    fn split_other(&mut self, other: usize, then: &mut Vec<Task<'s, 'd, 'gc>>) -> (Split, usize) {
        match self.arms[other] {
            Arm::Raw(expr) if matches!(self.src[expr], Node::Quote(_) | Node::Ref(_)) => {
                let copy = self.src.add(self.src[expr]);
                (Split::Copied(other), self.arm_raw(copy))
            }
            Arm::Join(join) => {
                self.arms.push(Arm::Join(join));
                (Split::Copied(other), self.arms.len() - 1)
            }
            Arm::Raw(expr) => {
                let id = self.supply.fresh_lambda();
                let params = self.src.list(Vec::<Var>::new());
                let clauses = self.src.list([Clause { optional: 0, params, rest: None, body: expr }]);
                let fun = self.src.function(Function { id, clauses, join: true });
                let join = self.supply.fresh_var();
                then.extend(self.body_tasks(fun));
                then.push(Task::Function(fun));
                self.arms.push(Arm::Join(join));
                self.arms.push(Arm::Join(join));
                (Split::Joined(JoinArm { join, arm: self.arms.len() - 2 }), self.arms.len() - 1)
            }
            Arm::If(..) => unreachable!("splittable refuses a nested if"),
        }
    }

    /// Finishes an `if` whose `else` moved into `join`: after the join is built, the `if` of `test`, `consequent` and `other` is
    /// simplified as an arm of its own, and the join is bound around it. The join is built first so that its body is optimized
    /// without the facts that `test` gives its branches. It is called only in tail position of the `if`, so contification makes it
    /// a block of the frame: the code of the `else` is written once and no closure is made.
    fn joined(&mut self, join: JoinArm, test: Id<'d>, consequent: usize, other: usize, then: &mut Vec<Task<'s, 'd, 'gc>>, after: Vec<Task<'s, 'd, 'gc>>) {
        self.arms.push(Arm::If(test, consequent, other));
        then.extend([Task::Arm(self.arms.len() - 1), Task::BranchJoined(join.join)]);
        then.extend(after.into_iter().rev());
    }

    /// Checks whether expression `expr` satisfies type predicate `pred`, based on currently known type facts.
    pub(super) fn of_kind(&self, pred: Intrinsic, expr: Id<'d>) -> Option<bool> {
        // A struct instance satisfies `struct?` and disproves all other disjoint primitive type predicates.
        if let Some(subject) = self.subject(expr)
            && self.known(subject).is_some_and(|known| !known.is.is_empty())
        {
            return Some(pred == Intrinsic::IsStruct);
        }
        let Node::Ref(var) = self.out[expr] else { return None };
        if let Some(&known) = self.pred_facts.get(&(pred, var)) {
            return Some(known);
        }
        if self.known_structs.contains_key(&var) {
            return Some(pred == Intrinsic::IsStruct);
        }
        // Deduces predicate outcome from known predicate facts using implications:
        // if `P` implies `Q` and `P` holds, `Q` is true; if `Q` implies `P` and `P` is false, `Q` is false; if `P` and `Q` are disjoint and `P` holds, `Q` is false.
        if self.pred_facts.iter().any(|(&(other, fact_var), &val)| fact_var == var && val && other.implies(pred)) {
            return Some(true);
        }
        if self.pred_facts.iter().any(|(&(other, fact_var), &val)| fact_var == var && !val && pred.implies(other)) || self.pred_facts.iter().any(|(&(other, fact_var), &val)| fact_var == var && val && pred.is_disjoint(other)) {
            return Some(false);
        }
        None
    }

    /// Evaluates whether the already-optimized condition `test` statically evaluates to true or false under current facts.
    pub(super) fn decided(&self, test: Id<'d>) -> Option<bool> {
        match self.out[test] {
            Node::Quote(value) => Some(value.is_true()),
            Node::Ref(var) if self.truthy_vars.contains(&var) => Some(true),
            Node::Ref(var) if self.falsy_vars.contains(&var) => Some(false),
            Node::Intrinsic(..) if let Some((subject, kind)) = self.struct_test(test) => self.derives(subject, kind),
            Node::Intrinsic(Prim::Intrinsic(pred), args) if pred.is_type_predicate() && let [tested] = self.out[args] => self.of_kind(pred, tested),
            _ => None,
        }
    }
}

/// How [`Cp0::split_other`] split an `else` arm.
#[derive(Clone, Copy)]
enum Split {
    /// The arm is kept, and its twin copies it.
    Copied(usize),
    /// The arm moved into a join.
    Joined(JoinArm),
}

/// A join made by [`Cp0::split_other`]: its variable, and the arm that calls it in place of the `else`.
#[derive(Clone, Copy)]
struct JoinArm {
    join: Var,
    arm: usize,
}

impl Split {
    /// Returns the arm to use in place of the `else` that was split.
    fn arm(self) -> usize {
        match self {
            Split::Copied(arm) => arm,
            Split::Joined(join) => join.arm,
        }
    }
}
