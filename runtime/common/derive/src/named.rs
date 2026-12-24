use std::collections::HashSet;

use proc_macro2::TokenStream;
use quote::quote;
use syn::parse::{Parse, ParseStream};
use syn::{Data, DeriveInput, Error, Expr, Fields, LitStr, Token, Type};

use crate::attribute;

/// What `#[name(..)]` says of a variant: its name, and its value if the enum has `#[data(Type)]`.
struct Written {
    name: LitStr,
    value: Option<Expr>,
}

impl Parse for Written {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let name = input.parse()?;
        let mut value = None;
        if !input.is_empty() {
            input.parse::<Token![,]>()?;
            value = Some(input.parse()?);
        }
        Ok(Self { name, value })
    }
}

pub(crate) fn expand(input: TokenStream) -> syn::Result<TokenStream> {
    let item: DeriveInput = syn::parse2(input)?;
    let name = &item.ident;
    let Data::Enum(declared) = &item.data else {
        return Err(Error::new_spanned(name, "only an enum has named variants"));
    };
    if !item.generics.params.is_empty() {
        return Err(Error::new_spanned(&item.generics, "a named enum can't be generic"));
    }
    let data: Option<Type> = match attribute(&item.attrs, "data")? {
        Some(attribute) => Some(attribute.parse_args()?),
        None => None,
    };
    let mut seen = HashSet::new();
    let mut variants = Vec::new();
    let mut names = Vec::new();
    let mut values = Vec::new();
    for variant in &declared.variants {
        if !matches!(variant.fields, Fields::Unit) {
            return Err(Error::new_spanned(variant, "a named variant has no fields"));
        }
        let Some(attribute) = attribute(&variant.attrs, "name")? else {
            return Err(Error::new_spanned(variant, "write `#[name(\"..\")]` on the variant"));
        };
        let written: Written = attribute.parse_args()?;
        if !seen.insert(written.name.value()) {
            return Err(Error::new_spanned(&written.name, "two variants have this name"));
        }
        match (written.value, &data) {
            (Some(value), Some(_)) => values.push(value),
            (None, None) => {}
            (Some(value), None) => return Err(Error::new_spanned(value, "a variant has a value only if the enum has `#[data(Type)]`")),
            (None, Some(_)) => return Err(Error::new_spanned(&written.name, "the value of the variant comes after its name")),
        }
        variants.push(&variant.ident);
        names.push(written.name);
    }
    let with_data = data.map(|data| {
        quote! {
            /// Returns the value that the variant is declared with, after its name.
            const fn data(&self) -> #data {
                match self {
                    #(Self::#variants => #values,)*
                }
            }
        }
    });
    Ok(quote! {
        impl #name {
            /// Every variant, in the order of declaration.
            pub const ALL: &'static [#name] = &[#(#name::#variants),*];

            /// Returns the name of the variant.
            pub fn name(&self) -> &'static str {
                match self {
                    #(Self::#variants => #names,)*
                }
            }

            #with_data
        }
    })
}
