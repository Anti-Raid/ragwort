//! Procedural macros for `ragwort_common_types`: `#[derive(Object)]` and `#[derive(ObjectGroup)]`, which declare `ragwort_common_types::gc` object
//! types, and `#[derive(Named)]`, which declares enums of named built-ins. The code they
//! generate is safe Rust.
//!
//! `#[derive(Intrinsics)]` declares the intrinsics of `ragwort_common_intrinsics`. `#[derive(BuiltinStruct)]` is for `ragwort_common_core`, which
//! exports it and documents it.

mod builtin;
mod intrinsics;
mod named;
mod objects;

use syn::{Attribute, Error};

/// Returns the one attribute of `attrs` named `name`, or `None` if there is none.
fn attribute<'a>(attrs: &'a [Attribute], name: &str) -> syn::Result<Option<&'a Attribute>> {
    let mut found = None;
    for attribute in attrs {
        if attribute.path().is_ident(name) {
            if found.is_some() {
                return Err(Error::new_spanned(attribute, format!("`#[{name}(..)]` is written twice")));
            }
            found = Some(attribute);
        }
    }
    Ok(found)
}

/// Declares a `ragwort_common_types::gc` object type with the fields of a struct. See the docs of that module for the syntax
/// and the generated code.
#[proc_macro_derive(Object, attributes(items, header))]
pub fn object(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    objects::expand_object(input.into()).unwrap_or_else(syn::Error::into_compile_error).into()
}

/// Numbers the object types that an enum lists. See the docs of `ragwort_common_types::gc` for the syntax and the generated code.
#[proc_macro_derive(ObjectGroup, attributes(group))]
pub fn object_group(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    objects::expand_group(input.into()).unwrap_or_else(syn::Error::into_compile_error).into()
}

/// Gives each variant of an enum the name in its `#[name("..")]`. The generated `name` method returns the name of a variant, and
/// `ALL` is a slice of the variants in order. The variants have no fields, and the names must be distinct.
///
/// # Data
///
/// With `#[data(Type)]` on the enum, each variant has `#[name("..", value)]`. The enum then gets a private
/// `const fn data(&self) -> Type`, which returns the value of a variant. The properties of each variant are then written once, on the
/// line that declares it:
///
/// ```text
/// #[derive(Named)]
/// #[data(u8)]
/// pub enum Shape {
///     /// Three sides.
///     #[name("triangle", 3)] Triangle,
///     #[name("square", 4)] Square,
/// }
/// ```
#[proc_macro_derive(Named, attributes(name, data))]
pub fn named(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    named::expand(input.into()).unwrap_or_else(syn::Error::into_compile_error).into()
}

/// Implements `ragwort_common_core::Group` for an enum of operations. See the docs of that trait for the syntax and the
/// generated code.
#[proc_macro_derive(Intrinsics, attributes(area, op))]
pub fn intrinsics(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    intrinsics::expand(input.into()).unwrap_or_else(syn::Error::into_compile_error).into()
}

/// Declares a builtin struct with the fields of a Rust struct. See the docs of `ragwort_common_core::structs::Declaration` for
/// the syntax and the generated code.
#[proc_macro_derive(BuiltinStruct, attributes(builtin, field, mutable, host_written, private))]
pub fn builtin_struct(input: proc_macro::TokenStream) -> proc_macro::TokenStream {
    builtin::expand(input.into()).unwrap_or_else(syn::Error::into_compile_error).into()
}
