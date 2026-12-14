use proc_macro2::{TokenStream, TokenTree};
use quote::{format_ident, quote, ToTokens};
use syn::{Data, DeriveInput, Error, Fields, Index};

/// Returns whether the type `ty` mentions the identifier `ident`. This check breaks cycles in
/// const evaluation on recursive data structures.
fn contains_ident(ty: &syn::Type, ident: &syn::Ident) -> bool {
    contains_ident_stream(ty.to_token_stream(), ident)
}

fn contains_ident_stream(stream: TokenStream, ident: &syn::Ident) -> bool {
    stream.into_iter().any(|tree| match tree {
        TokenTree::Ident(candidate) => candidate == *ident,
        TokenTree::Group(group) => contains_ident_stream(group.stream(), ident),
        _ => false,
    })
}

/// Returns three pieces of code for `fields`: a pattern that binds the fields, the code that
/// writes the bound fields, and the code that reads the fields and builds a value with `make`.
fn parts(fields: &Fields, make: TokenStream) -> (TokenStream, TokenStream, TokenStream) {
    let wire = quote!(::ragwort_common_types::wire);
    match fields {
        Fields::Unit => (quote!(), quote!(), quote!(#make)),
        Fields::Named(named) => {
            let names: Vec<_> = named.named.iter().map(|field| field.ident.clone()).collect();
            let pattern = quote!({ #(#names),* });
            let write = quote!(#(#wire::Wire::write(#names, out);)*);
            let read = quote!(#make { #(#names: #wire::Wire::read(input)?),* });
            (pattern, write, read)
        }
        Fields::Unnamed(unnamed) => {
            let names: Vec<_> = (0..unnamed.unnamed.len()).map(|i| format_ident!("field{i}")).collect();
            let pattern = quote!((#(#names),*));
            let write = quote!(#(#wire::Wire::write(#names, out);)*);
            let reads = names.iter().map(|_| quote!(#wire::Wire::read(input)?));
            let read = quote!(#make(#(#reads),*));
            (pattern, write, read)
        }
    }
}

/// Returns the names and types of `fields` as text, for the shape hash.
fn text(fields: &Fields) -> String {
    let mut text = String::new();
    for field in fields {
        let (name, ty) = (field.ident.as_ref().map_or(String::new(), |name| name.to_string()), &field.ty);
        text.push_str(&format!("{name}:{};", quote!(#ty)));
    }
    text
}

pub(crate) fn expand(input: TokenStream) -> Result<TokenStream, Error> {
    let item: DeriveInput = syn::parse2(input)?;
    if !item.generics.params.is_empty() {
        return Err(Error::new_spanned(&item.generics, "a type with parameters has no one binary form"));
    }
    let wire = quote!(::ragwort_common_types::wire);
    let name = &item.ident;
    let mut shape = name.to_string();
    let mut field_tys = Vec::new();
    let (write, read) = match &item.data {
        Data::Struct(data) => {
            shape.push_str(&text(&data.fields));
            for field in &data.fields {
                if !contains_ident(&field.ty, name) {
                    field_tys.push(&field.ty);
                }
            }
            let (pattern, write, read) = parts(&data.fields, quote!(Self));
            (quote!(let Self #pattern = self; #write), quote!(Ok(#read)))
        }
        Data::Enum(data) => {
            if data.variants.len() > usize::from(u16::MAX) {
                return Err(Error::new_spanned(&data.variants, "more variants than a `u16` counts"));
            }
            let (mut writes, mut reads) = (Vec::new(), Vec::new());
            for (place, variant) in data.variants.iter().enumerate() {
                shape.push_str(&format!("|{}{}", variant.ident, text(&variant.fields)));
                for field in &variant.fields {
                    if !contains_ident(&field.ty, name) {
                        field_tys.push(&field.ty);
                    }
                }
                let ident = &variant.ident;
                let place = Index::from(place);
                let (pattern, write, read) = parts(&variant.fields, quote!(Self::#ident));
                writes.push(quote!(Self::#ident #pattern => { out.u16(#place); #write }));
                reads.push(quote!(#place => Ok(#read)));
            }
            (quote!(match self { #(#writes)* }), quote!(match input.u16()? { #(#reads,)* _ => Err(#wire::Malformed) }))
        }
        Data::Union(data) => return Err(Error::new_spanned(data.union_token, "a union has no binary form")),
    };
    let mut shape_expr = quote!(#wire::shape_of(#shape));
    for ty in field_tys {
        shape_expr = quote!(#wire::mix(#shape_expr, <#ty as #wire::Wire>::SHAPE));
    }
    Ok(quote! {
        impl #wire::Wire for #name {
            const SHAPE: u64 = #shape_expr;

            fn write(&self, out: &mut #wire::Writer) {
                #write
            }

            fn read(input: &mut #wire::Reader<'_>) -> ::core::result::Result<Self, #wire::Malformed> {
                #read
            }
        }
    })
}
