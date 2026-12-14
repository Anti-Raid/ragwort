use quote::quote;

use super::{CONCRETE_CONTEXT, expand_call};

/// A first parameter `&mut T` whose `T` is no type parameter is a context of one back end, which a host call cannot take.
#[test]
fn a_concrete_context_is_refused() {
    let attribute = quote!(name = "one-back-end");
    let item = quote! {
        fn one_back_end<'s, 'gc>(cx: &mut VmCx<'s, 'gc>) -> bool {
            true
        }
    };
    let refused = expand_call(attribute, item).err().map(|error| error.to_string());
    assert_eq!(refused.as_deref(), Some(CONCRETE_CONTEXT));
}

/// A generic context is taken.
#[test]
fn a_generic_context_is_taken() {
    let attribute = quote!(name = "generic");
    let item = quote! {
        fn generic<'gc, C: HostCx<'gc>>(cx: &mut C, table: C::Table) -> C::Str {
            cx.string("x").unwrap()
        }
    };
    assert!(expand_call(attribute, item).is_ok());
}
