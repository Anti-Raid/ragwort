use proc_macro2::{Literal, TokenStream};
use quote::{format_ident, quote};
use syn::{Data, DeriveInput, Error, Fields};

pub(crate) fn expand(input: TokenStream) -> syn::Result<TokenStream> {
    let item: DeriveInput = syn::parse2(input)?;
    let name = &item.ident;
    let Data::Enum(declared) = &item.data else {
        return Err(Error::new_spanned(name, "only an enum can be packed"));
    };
    if !item.generics.params.is_empty() {
        return Err(Error::new_spanned(&item.generics, "a packed enum can't be generic"));
    }
    if declared.variants.len() > 256 {
        return Err(Error::new_spanned(name, "a packed enum has at most 256 variants"));
    }
    let krate = quote!(::ragwort_common_core::packed);
    let mut packs = Vec::new();
    let mut unpacks = Vec::new();
    let mut checks = Vec::new();
    for (number, variant) in declared.variants.iter().enumerate() {
        let number = Literal::u32_unsuffixed(number as u32);
        let ident = &variant.ident;
        let mut fields = Vec::new();
        let mut types = Vec::new();
        match &variant.fields {
            Fields::Unit => {}
            Fields::Named(named) => {
                for field in &named.named {
                    fields.push(field.ident.clone());
                    types.push(&field.ty);
                }
            }
            Fields::Unnamed(_) => return Err(Error::new_spanned(variant, "the fields of a packed variant have names")),
        }
        // Each field starts after the ones before it.
        let mut starts = Vec::new();
        for index in 0..types.len() {
            let before = &types[..index];
            starts.push(quote!(const { 8 #(+ <#before as #krate::Field>::BITS)* }));
        }
        let message = format!("the fields of `{ident}` take more than 24 bits");
        checks.push(quote!(assert!(0 #(+ <#types as #krate::Field>::BITS)* <= 24, #message);));
        let locals: Vec<_> = (0..types.len()).map(|index| format_ident!("field{index}")).collect();
        packs.push(quote!(Self::#ident { #(#fields: #locals),* } => #number #(| #krate::Field::pack(#locals) << #starts)*));
        unpacks.push(quote!(#number => Self::#ident { #(#fields: <#types as #krate::Field>::unpack(word >> #starts)),* }));
    }
    Ok(quote! {
        const _: () = { #(#checks)* };

        impl #krate::Packed for #name {
            #[inline(always)]
            fn pack(self) -> u32 {
                match self {
                    #(#packs,)*
                }
            }

            #[inline(always)]
            fn unpack(word: u32) -> ::core::option::Option<Self> {
                ::core::option::Option::Some(match word & 0xFF {
                    #(#unpacks,)*
                    _ => return ::core::option::Option::None,
                })
            }
        }
    })
}
