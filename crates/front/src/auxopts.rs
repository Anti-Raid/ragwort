//! Auxiliary passes: optional rewrites of a lowered form that make it faster to run. A back end says which ones it wants with
//! [`Backend::auxopts`](crate::Backend::auxopts). `L0` as the `lower` pass makes it is the program as written, so a reader that
//! wants that, such as a type checker, skips them.
//!
//! - [`unfold`]: replaces each call of an import whose template holds local procedures, such as the loop of `for-each`, with the
//!   template's body.
//! - [`structs`]: replaces each call of a struct procedure of the module, such as a constructor or a field accessor, with the
//!   operation that the procedure does.
//! - [`inline`]: replaces each call of a procedure that has an inline template with the template's body. The procedure is an import
//!   or a procedure of the module. With only [`AuxOpts::wrappers`], it expands just the imports that are wrappers, such as `car`.
//! - [`escapes`]: turns a call of `call/cc` whose continuation only leaves the call into a block.
//!
//! They run in this order. The first three read the [`Call`]s that `lower` lists, and rewrite them in place: the node of a call
//! then holds its expansion. So the other nodes keep their IDs, and an expansion holds no listed call.

pub mod escapes;
pub mod inline;
pub mod structs;
pub mod unfold;

use ragwort_types::gc::{Mutation, Value};
use ragwort_types::vector::AnyVector;

use crate::Var;
use crate::ir::l0::{Call, Id, L0};
use crate::ir::{Origins, Supply};
use crate::hash::HashMap;
use crate::module::{Import, Unit};

/// The auxiliary passes that a back end asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuxOpts {
    pub unfold: bool,
    pub structs: bool,
    pub inline: bool,
    /// Expands the calls of imports whose template is one operation, such as `car`. [`AuxOpts::inline`] expands these too.
    ///
    /// Without [`AuxOpts::inline`], a module keeps templates only of its procedures that are wrappers. So a module that imports it
    /// inlines only those, whatever its own back end.
    pub wrappers: bool,
    pub escapes: bool,
}

impl AuxOpts {
    /// Every pass.
    pub const ALL: Self = Self { unfold: true, structs: true, inline: true, wrappers: true, escapes: true };
    /// No pass. The form stays as written.
    pub const NONE: Self = Self { unfold: false, structs: false, inline: false, wrappers: false, escapes: false };
}

/// A lowered form that the passes rewrite.
pub struct Form<'f, 'id, 'gc> {
    pub mc: &'f Mutation<'gc>,
    pub tree: &'f mut L0<'id, 'gc>,
    pub root: Id<'id>,
    /// The calls that `lower` listed.
    pub calls: &'f [Call<'id, 'gc>],
    /// The nodes known to hold an import's procedure: the reads of constant imports that `lower` listed, and the copies and reads
    /// that expansions make. An expansion's call of one is expanded too. See [`inline`].
    pub known: HashMap<Id<'id>, Import<'gc>>,
    pub names: &'f mut Origins<'gc>,
    /// Hands out the variables that expansions bind.
    pub supply: &'f mut Supply,
    /// The names of the module's variables, indexed by slot.
    pub slots: Option<AnyVector<'gc>>,
    /// The module context, if the form is a top-level form of a module.
    pub unit: Option<&'f Unit<'f, 'gc>>,
}

impl<'id, 'gc> Form<'_, 'id, 'gc> {
    /// Puts `expansion` in the place of the call `at`. The call's node then holds the expansion's root, at the root's site.
    fn replace(&mut self, at: Id<'id>, expansion: Id<'id>) {
        let (node, site) = (self.tree[expansion], self.tree.site(expansion));
        self.tree.set(at, node);
        self.tree.set_site(at, site);
    }

    fn fresh_var(&mut self) -> Var {
        self.supply.fresh_var()
    }

    /// Returns the name of module variable `slot`, if the module records one.
    fn slot_name(&self, slot: u32) -> Option<Value<'gc>> {
        self.slots?.get(self.mc, slot as usize)
    }
}
