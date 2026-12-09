//! Pass (`L4 -> L4`): turns a chain of `if` tests of one variable into a [`Node::Cases`], which [`crate::l5`] lowers to one jump.
//!
//! Two kinds of chains qualify:
//! - Tests against constant keys: `eq?`, `eqv?` or `equal?` with a constant, or `memq`, `memv` or `member` with a constant list.
//!   The keys are fixnums, characters, symbols, keywords or strings. See [`chain`].
//! - Type tests: a predicate that the kind of a value decides, `kind-in?`, `not` of one, or an `or` of them. See [`kind_chain`].
//!
//! ```text
//! (if (eqv? x 1) a (if (eqv? x 2) b (if (memv x '(3 4)) c d)))  =>  (cases x [1 -> a, 2 -> b, 3 -> c, 4 -> c] d)
//! ```
//!
//! The tests are dropped: each reads a variable and a constant, and has no effect.

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::pair::Pairs;
use ragwort_types::string::Strings;
use ragwort_types::symbol::{Keyword, Symbol};
use ragwort_vm_core::CoreIntrinsic;
use ragwort_vm_core::kind::{Kind, Kinds};

use crate::Prim;
use crate::ir::l4::{Case, Id, L4, Match, Node};

/// Minimum distinct keys for [`chain`] to make a switch instead of branches.
const MIN_ARMS: usize = 3;

/// Minimum kind-test arms for [`kind_chain`] to make a switch.
/// Benchmarks: a switch costs ~68 insns; a chain costs 43 / 98 / 168 by the arm that matches. With 2 arms the
/// chain wins whenever the first arm matches more than half the time, so switches start at 3.
const MIN_KIND_ARMS: usize = 3;

/// Maximum constant list length in a single `memv`/`memq`/`member` test before stopping chain collection.
const MAX_LISTED: usize = 256;

/// Maximum keys that a scanned switch can hold. A chain with more keys needs a dense or hashed table.
const MAX_KEYS: usize = 255;

/// A chain found by [`chain`] or [`kind_chain`].
struct Chain<'id, 'gc> {
    arms: Vec<Id<'id>>,
    /// Each key and the first arm that it selects.
    keys: Vec<(Value<'gc>, usize)>,
    /// How strings compare: `Some(true)` for `equal?`/`member`, `Some(false)` for `eq?`/`eqv?`, `None` if no key is a string.
    equal: Option<bool>,
    default: Id<'id>,
}

/// Replaces every qualifying chain under `root`, in every function, with a [`Node::Cases`].
pub(crate) fn find<'id, 'gc>(mc: &Mutation<'gc>, tree: &mut L4<'id, 'gc>, root: Id<'id>) {
    let mut todo = vec![root];
    while let Some(id) = todo.pop() {
        if let Node::If(..) = tree[id] {
            let found = match kind_chain(tree, id) {
                Some((value, found)) => Some((value, found, Match::Kind)),
                None => match chain(mc, tree, id) {
                    Some((value, found)) if found.equal == Some(true) => Some((value, found, Match::Equal)),
                    Some((value, found)) => Some((value, found, Match::Eqv)),
                    None => None,
                },
            };
            if let Some((value, found, test)) = found {
                let mut cases = Vec::with_capacity(found.keys.len());
                for &(key, arm) in &found.keys {
                    cases.push(Case { key, arm: u32::try_from(arm).unwrap_or(u32::MAX) });
                }
                let cases = tree.list(cases);
                let arms = tree.list(found.arms);
                tree.set(id, Node::Cases(value, cases, test, arms, found.default));
            }
        }
        // A node is decided before its children, so the arms of a chain can hold chains of their own.
        tree.children(id, |child| todo.push(child));
        tree.bodies(id, |body| todo.push(body));
    }
}

/// Returns whether `first` and `second` refer to the same variable.
fn same<'id>(tree: &L4<'id, '_>, first: Id<'id>, second: Id<'id>) -> bool {
    matches!((tree[first], tree[second]), (Node::Ref(first), Node::Ref(second)) if first == second)
}

/// Returns the first fixnum and the size of a table for `keys`, if they are fixnums that fill at least half of it. The first fixnum
/// must fit an `i16`.
pub(crate) fn dense(keys: &[(Value<'_>, usize)]) -> Option<(i16, usize)> {
    let mut low = i64::MAX;
    let mut high = i64::MIN;
    for &(key, _) in keys {
        let key = key.as_fixnum()?;
        low = low.min(key);
        high = high.max(key);
    }
    let size = usize::try_from(high.checked_sub(low)?.checked_add(1)?).ok()?;
    if size > 2 * keys.len() {
        return None;
    }
    Some((i16::try_from(low).ok()?, size))
}

/// Returns whether `keys` can be looked up in a hash table. Without `equal`, a table hashes strings by their characters, so every
/// string key must be interned to be found by identity.
pub(crate) fn tabled<'gc>(mc: &Mutation<'gc>, keys: &[Value<'gc>], equal: bool) -> bool {
    if equal {
        return true;
    }
    let strings = Strings::new(mc);
    keys.iter().all(|&key| strings.string(key).is_none_or(|string| strings.is_interned(string)))
}

/// Returns the chain of tests of one variable against constant keys that starts at `expr`. It needs at least [`MIN_ARMS`]
/// distinct keys, one string comparison mode, and keys that some table can hold.
fn chain<'id, 'gc>(mc: &Mutation<'gc>, tree: &L4<'id, 'gc>, expr: Id<'id>) -> Option<(Id<'id>, Chain<'id, 'gc>)> {
    let mut value = None;
    let mut chain = Chain { arms: Vec::new(), keys: Vec::new(), equal: None, default: expr };
    let mut constants = Vec::new();
    while let Node::If(test, then, other) = tree[chain.default] {
        constants.clear();
        let Some((reference, equal)) = tested(mc, tree, test, &mut constants) else { break };
        if value.is_some_and(|value| !same(tree, value, reference)) {
            break;
        }
        let strings = Strings::new(mc);
        if constants.iter().any(|&constant| strings.string(constant).is_some()) {
            if chain.equal.is_some_and(|before| before != equal) {
                break;
            }
            chain.equal = Some(equal);
        }
        let arm = chain.arms.len();
        let before = chain.keys.len();
        for &key in &constants {
            if !chain.keys.iter().any(|&(seen, _)| seen == key) {
                chain.keys.push((key, arm));
            }
        }
        if chain.keys.len() == before {
            break;
        }
        value = Some(reference);
        chain.arms.push(then);
        chain.default = other;
    }
    if chain.keys.len() < MIN_ARMS {
        return None;
    }
    if dense(&chain.keys).is_none() && chain.keys.len() > MAX_KEYS {
        let mut keys = Vec::with_capacity(chain.keys.len());
        for &(key, _) in &chain.keys {
            keys.push(key);
        }
        if !tabled(mc, &keys, chain.equal.unwrap_or(false)) {
            return None;
        }
    }
    Some((value?, chain))
}

/// Returns the chain of type tests of one variable that starts at `expr`, with at least [`MIN_KIND_ARMS`] arms. Its keys are the
/// numbers of kinds. It stops at another test, another variable, or a test that no kind left can pass.
fn kind_chain<'id, 'gc>(tree: &L4<'id, 'gc>, expr: Id<'id>) -> Option<(Id<'id>, Chain<'id, 'gc>)> {
    let mut value = None;
    let mut chain = Chain { arms: Vec::new(), keys: Vec::new(), equal: None, default: expr };
    let mut taken = Kinds::NONE;
    while let Node::If(test, then, other) = tree[chain.default] {
        let Some((reference, kinds)) = kind_test(tree, test) else { break };
        let fresh = kinds.without(taken);
        if value.is_some_and(|value| !same(tree, value, reference)) || fresh.is_empty() {
            break;
        }
        let arm = chain.arms.len();
        for &kind in Kind::ALL {
            if fresh.has(kind) {
                chain.keys.push((Value::fixnum(i64::from(kind.number())).expect("the number of a kind is a fixnum"), arm));
            }
        }
        taken = taken.or(kinds);
        value = Some(reference);
        chain.arms.push(then);
        chain.default = other;
    }
    if chain.arms.len() < MIN_KIND_ARMS {
        return None;
    }
    Some((value?, chain))
}

/// Returns the reference and the kinds of a type test: a predicate that the kind decides, `kind-in?`, `not` of one, or an `or`
/// (`(if a #t b)`) of such tests of one variable.
fn kind_test<'id>(tree: &L4<'id, '_>, test: Id<'id>) -> Option<(Id<'id>, Kinds)> {
    let mut found: Option<(Id<'id>, Kinds)> = None;
    let mut at = test;
    loop {
        let (single, rest) = match tree[at] {
            Node::If(first, then, other) if matches!(tree[then], Node::Quote(Value::TRUE)) => (first, Some(other)),
            _ => (at, None),
        };
        let (reference, kinds) = one_kind_test(tree, single)?;
        found = match found {
            None => Some((reference, kinds)),
            Some((seen, all)) => {
                if !same(tree, seen, reference) {
                    return None;
                }
                Some((seen, all.or(kinds)))
            }
        };
        match rest {
            Some(next) => at = next,
            None => return found,
        }
    }
}

/// Returns the reference and the kinds of one test of [`kind_test`] that is no `or`.
fn one_kind_test<'id>(tree: &L4<'id, '_>, test: Id<'id>) -> Option<(Id<'id>, Kinds)> {
    let Node::Intrinsic(Prim::Core(intrinsic), args) = tree[test] else { return None };
    match (intrinsic, &tree[args]) {
        (CoreIntrinsic::Not, &[inner]) => {
            let Node::Intrinsic(Prim::Core(negated), _) = tree[inner] else { return None };
            if negated == CoreIntrinsic::Not {
                return None;
            }
            let (reference, kinds) = one_kind_test(tree, inner)?;
            Some((reference, kinds.not()))
        }
        (CoreIntrinsic::IsKindIn, &[value, set]) => {
            let (Node::Ref(_), Node::Quote(set)) = (tree[value], tree[set]) else { return None };
            Some((value, Kinds::from_bits(set.as_fixnum()?)?))
        }
        (predicate, &[value]) => {
            let Node::Ref(_) = tree[value] else { return None };
            Some((value, Kinds::tested_by(predicate)?))
        }
        _ => None,
    }
}

/// Returns the reference of `test` if it is a test of [`chain`], and whether it compares strings by their characters. Pushes its
/// constants onto `constants`.
fn tested<'id, 'gc>(mc: &Mutation<'gc>, tree: &L4<'id, 'gc>, test: Id<'id>, constants: &mut Vec<Value<'gc>>) -> Option<(Id<'id>, bool)> {
    let Node::Intrinsic(Prim::Core(intrinsic), args) = tree[test] else { return None };
    let &[first, second] = &tree[args] else { return None };
    let equal = matches!(intrinsic, CoreIntrinsic::Equal | CoreIntrinsic::Member);
    match (intrinsic, tree[first], tree[second]) {
        (CoreIntrinsic::Eq | CoreIntrinsic::Eqv | CoreIntrinsic::Equal, Node::Ref(_), Node::Quote(constant)) => {
            constants.push(key(mc, constant)?);
            Some((first, equal))
        }
        (CoreIntrinsic::Eq | CoreIntrinsic::Eqv | CoreIntrinsic::Equal, Node::Quote(constant), Node::Ref(_)) => {
            constants.push(key(mc, constant)?);
            Some((second, equal))
        }
        (CoreIntrinsic::Memq | CoreIntrinsic::Memv | CoreIntrinsic::Member, Node::Ref(_), Node::Quote(list)) => {
            let pairs = Pairs::new(mc);
            let length = usize::try_from(pairs.list_len(list)?).ok()?;
            if length > MAX_LISTED {
                return None;
            }
            for element in pairs.elements(list) {
                constants.push(key(mc, element)?);
            }
            Some((first, equal))
        }
        _ => None,
    }
}

/// Returns `constant` if it can be a key of a chain: a fixnum, a character, a symbol, a keyword or a string.
fn key<'gc>(mc: &Mutation<'gc>, constant: Value<'gc>) -> Option<Value<'gc>> {
    let keyed = constant.as_fixnum().is_some() || constant.as_char().is_some() || Symbol::of(constant).is_some() || Keyword::of(constant).is_some() || Strings::new(mc).string(constant).is_some();
    if keyed {
        Some(constant)
    } else {
        None
    }
}
