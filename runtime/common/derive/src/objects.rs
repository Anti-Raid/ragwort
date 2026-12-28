use proc_macro2::{Literal, TokenStream};
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::{Attribute, Data, DeriveInput, Error, Expr, Fields, GenericArgument, GenericParam, Ident, PathArguments, Token, Type};

use crate::attribute;

/// Names that a field cannot have. They are the methods of `Gc`, which would hide the field's
/// accessors, and the parameters of the constructor.
const RESERVED: [&str; 11] = ["item", "get", "set", "len", "is_empty", "entry", "set_entry", "items", "mc", "fill", "entries"];

fn krate() -> TokenStream {
    quote!(::ragwort_common_types::gc)
}

fn docs(attrs: &[Attribute]) -> Vec<Attribute> {
    attrs.iter().filter(|attribute| attribute.path().is_ident("doc")).cloned().collect()
}

/// What `#[group(..)]` says of an enum: the number of the group's first type.
struct Base(TokenStream);

impl Parse for Base {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let key: Ident = input.parse()?;
        if key != "base" {
            return Err(Error::new(key.span(), "a group has `base = number`"));
        }
        input.parse::<Token![=]>()?;
        let base: Expr = input.parse()?;
        Ok(Self(quote!(#base)))
    }
}

/// Returns `T` if `ty` is `Gc<'gc, T>`.
fn target(ty: &Type) -> Option<&Type> {
    let Type::Path(path) = ty else { return None };
    let last = path.path.segments.last()?;
    let PathArguments::AngleBracketed(arguments) = &last.arguments else { return None };
    if last.ident != "Gc" {
        return None;
    }
    match arguments.args.iter().collect::<Vec<_>>()[..] {
        [GenericArgument::Lifetime(_), GenericArgument::Type(target)] => Some(target),
        _ => None,
    }
}

pub(crate) fn expand_group(input: TokenStream) -> syn::Result<TokenStream> {
    let item: DeriveInput = syn::parse2(input)?;
    let krate = krate();
    let kind = &item.ident;
    let Data::Enum(data) = &item.data else {
        return Err(Error::new_spanned(kind, "a group is an enum with a variant for each type"));
    };
    if !matches!(item.generics.params.iter().collect::<Vec<_>>()[..], [GenericParam::Lifetime(_)]) {
        return Err(Error::new_spanned(kind, "a group has one lifetime, `'gc`"));
    }
    let base = match attribute(&item.attrs, "group")? {
        Some(attribute) => attribute.parse_args::<Base>()?.0,
        None => quote!(#krate::FIRST_TYPE),
    };
    let mut names = Vec::new();
    let mut types = Vec::new();
    for variant in &data.variants {
        let object = match &variant.fields {
            Fields::Unnamed(fields) if fields.unnamed.len() == 1 => target(&fields.unnamed[0].ty),
            _ => None,
        };
        let Some(object) = object else {
            return Err(Error::new_spanned(variant, "a variant is written `Name(Gc<'gc, Type>)`"));
        };
        names.push(&variant.ident);
        types.push(object);
    }
    if names.is_empty() {
        return Err(Error::new_spanned(kind, "a group has at least one type"));
    }
    let count = u16::try_from(names.len()).map_err(|_| Error::new_spanned(kind, "too many types"))?;
    let numbers: Vec<Literal> = (0..count).map(Literal::u16_unsuffixed).collect();
    let count = Literal::u16_unsuffixed(count);
    Ok(quote! {
        #[allow(dead_code)]
        impl #kind<'_> {
            /// The type number of the group's first type.
            pub const BASE: u16 = #base;
            /// One past the last type number of the group. The next group can start here.
            pub const END: u16 = Self::BASE + #count;
            /// The collector's descriptor of each of the group's types, in order.
            pub const DESCS: &'static [&'static #krate::Desc] = &[#(&<#types as #krate::Object>::DESC),*];
        }

        #[allow(dead_code)]
        impl<'gc> #kind<'gc> {
            /// Returns the variant for the object that `value` refers to, chosen by the type number in
            /// the value word. Returns `None` if `value` does not refer to an object of this group.
            #[inline(always)]
            pub fn of(value: #krate::Value<'gc>) -> ::core::option::Option<Self> {
                let (ty, index) = value.object_parts()?;
                match ty.wrapping_sub(Self::BASE) {
                    #(#numbers => ::core::option::Option::Some(Self::#names(#krate::Gc::forge(index))),)*
                    _ => ::core::option::Option::None,
                }
            }

            #[inline(always)]
            pub fn value(self, mc: &#krate::Mutation<'gc>) -> #krate::Value<'gc> {
                match self {
                    #(Self::#names(gc) => #krate::Value::object(mc, gc),)*
                }
            }
        }

        #(
            impl #krate::InGroup for #types {
                const NUMBER: u16 = #kind::BASE + #numbers;
            }
        )*
    })
}

/// A field that takes words of its own.
struct Field {
    docs: Vec<Attribute>,
    name: Ident,
    /// The field's type, which implements `slot::Slot`.
    ty: Type,
}

/// A field that lives in the object's header, in the bits that the collector leaves free.
struct HeaderField {
    docs: Vec<Attribute>,
    name: Ident,
    header: Header,
}

/// What `#[header(..)]` says of a field.
struct Header {
    place: HeaderPlace,
    /// Whether the field has a setter.
    mutable: bool,
}

#[derive(Clone, Copy, PartialEq)]
enum HeaderPlace {
    Bits,
    Count,
    /// Like `Count`, for a number that is an index in the host's list if the field in `Bits` says so.
    Index,
}

impl HeaderPlace {
    /// Returns the `HeaderPart` that holds the field.
    fn part(self) -> TokenStream {
        let krate = krate();
        if self == Self::Bits {
            quote!(#krate::slot::HeaderPart::Bits)
        } else {
            quote!(#krate::slot::HeaderPart::Count)
        }
    }
}

impl Parse for Header {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let place: Ident = input.parse()?;
        let place = match place.to_string().as_str() {
            "bits" => HeaderPlace::Bits,
            "count" => HeaderPlace::Count,
            "index" => HeaderPlace::Index,
            _ => return Err(Error::new(place.span(), "expected `bits`, `count` or `index`")),
        };
        let mut mutable = false;
        if !input.is_empty() {
            input.parse::<Token![,]>()?;
            let key: Ident = input.parse()?;
            if key != "mutable" {
                return Err(Error::new(key.span(), "expected `mutable`"));
            }
            mutable = true;
        }
        Ok(Self { place, mutable })
    }
}

/// Splits the fields of a struct into those with words of their own and those in the header, and checks them.
fn split_fields(fields: &Fields, has_items: bool) -> syn::Result<(Vec<Field>, Vec<HeaderField>)> {
    let mut own = Vec::new();
    let mut in_header: Vec<HeaderField> = Vec::new();
    for field in fields {
        let Some(name) = field.ident.clone() else {
            return Err(Error::new_spanned(field, "the fields of an object have names"));
        };
        if RESERVED.contains(&name.unraw().to_string().as_str()) {
            return Err(Error::new(name.span(), "reserved: a method of `Gc` or a constructor parameter"));
        }
        if !matches!(field.vis, syn::Visibility::Inherited) {
            return Err(Error::new_spanned(&field.vis, "fields take their object's visibility"));
        }
        let docs = docs(&field.attrs);
        let Some(attribute) = attribute(&field.attrs, "header")? else {
            if !in_header.is_empty() {
                return Err(Error::new(name.span(), "the fields in the header come last, as in the constructor"));
            }
            own.push(Field { docs, name, ty: field.ty.clone() });
            continue;
        };
        if !matches!(&field.ty, Type::Path(path) if path.path.is_ident("u32")) {
            return Err(Error::new_spanned(&field.ty, "a field in the header is a `u32`"));
        }
        in_header.push(HeaderField { docs, name, header: attribute.parse_args()? });
    }

    let mut bits = 0;
    let mut upper = 0;
    for field in &in_header {
        if field.header.place == HeaderPlace::Bits {
            bits += 1;
        } else if has_items {
            return Err(Error::new(field.name.span(), "the header holds the item count here, so only `bits` is free"));
        } else {
            upper += 1;
        }
        if bits > 1 || upper > 1 {
            return Err(Error::new(field.name.span(), "a header has room for one `bits` and one `count` or `index`"));
        }
    }
    if let Some(field) = in_header.iter().find(|field| field.header.place == HeaderPlace::Index)
        && bits == 0
    {
        return Err(Error::new(field.name.span(), "an `index` needs a field in `bits` that says whether it is one"));
    }
    Ok((own, in_header))
}

pub(crate) fn expand_object(input: TokenStream) -> syn::Result<TokenStream> {
    let item: DeriveInput = syn::parse2(input)?;
    let krate = krate();
    let DeriveInput { attrs, vis, ident: name, generics, data } = &item;
    let Data::Struct(data) = data else {
        return Err(Error::new_spanned(name, "an object is a struct"));
    };
    if !generics.params.is_empty() {
        return Err(Error::new_spanned(generics, "an object has no parameters"));
    }
    let items: Option<Type> = match attribute(attrs, "items")? {
        Some(attribute) => Some(attribute.parse_args()?),
        None => None,
    };
    let records = match attribute(attrs, "records")? {
        Some(attribute) => {
            attribute.meta.require_path_only()?;
            true
        }
        None => false,
    };
    // An ephemeron takes two items, so `slot::Ephemeron` is no `slot::Item`.
    let ephemerons = matches!(&items, Some(Type::Path(path)) if path.path.segments.last().is_some_and(|last| last.ident == "Ephemeron"));
    let (fields, header) = split_fields(&data.fields, items.is_some())?;

    let field_names: Vec<&Ident> = fields.iter().map(|field| &field.name).collect();
    let plain_names: Vec<String> = fields.iter().map(|field| field.name.unraw().to_string()).collect();
    let consts: Vec<Ident> = fields.iter().map(|field| format_ident!("{}", field.name.unraw().to_string().to_uppercase(), span = field.name.span())).collect();
    let setters: Vec<Ident> = fields.iter().map(|field| format_ident!("set_{}", field.name.unraw(), span = field.name.span())).collect();
    let types: Vec<&Type> = fields.iter().map(|field| &field.ty).collect();
    let docs: Vec<&Vec<Attribute>> = fields.iter().map(|field| &field.docs).collect();
    let roles: Vec<TokenStream> = types.iter().map(|ty| quote!(<#ty as #krate::slot::Slot>::ROLE)).collect();
    // Each field starts after the words of the fields before it.
    let mut starts = Vec::new();
    for at in 0..=fields.len() {
        let before = &roles[..at];
        starts.push(quote!(#krate::slot::Role::words(&[#(#before),*])));
    }
    let words = &starts[fields.len()];
    let ends = &starts[1..];
    let starts = &starts[..fields.len()];

    let header_names: Vec<&Ident> = header.iter().map(|field| &field.name).collect();
    let header_plain: Vec<String> = header.iter().map(|field| field.name.unraw().to_string()).collect();
    let header_parts: Vec<TokenStream> = header.iter().map(|field| field.header.place.part()).collect();
    let header_docs: Vec<&Vec<Attribute>> = header.iter().map(|field| &field.docs).collect();
    let indexed = header.iter().any(|field| field.header.place == HeaderPlace::Index);
    let mut set_names = Vec::new();
    let mut set_parts = Vec::new();
    for field in &header {
        if field.header.mutable {
            set_names.push(format_ident!("set_{}", field.name.unraw(), span = field.name.span()));
            set_parts.push(field.header.place.part());
        }
    }

    let items_kind = match &items {
        None => quote!(#krate::Items::None),
        Some(_) if ephemerons => quote!(#krate::Items::Ephemerons),
        Some(ty) => quote!(<#ty as #krate::slot::Item>::ITEMS),
    };
    let item_type = match &items {
        None => quote!(::core::option::Option::None),
        Some(ty) => quote!(::core::option::Option::Some(<#ty as #krate::slot::Slot>::TYPE)),
    };
    // Items are written after the header, so the constructor adds the header's fields once the object is there.
    let add_header = if header.is_empty() || items.is_none() {
        quote!()
    } else {
        quote!(.inspect(|made| made.add_header(mc, __header)))
    };
    // A constructor without items only calls `alloc_fixed`. It is small enough to inline
    // everywhere, and the inlining must be forced: otherwise LLVM stops inlining it into large functions.
    let inline = if items.is_none() {
        quote!(#[inline(always)])
    } else {
        quote!(#[inline])
    };
    let (params, alloc, items_sig, items_impl) = match &items {
        None => (quote!(), quote!(mc.alloc_headed::<#name, _>(__words, __header)), quote!(), quote!()),
        Some(_) if ephemerons => (
            quote!(entries: usize),
            quote!(mc.alloc_items::<#name, _>(__words, entries.saturating_mul(2), #krate::Value::BROKEN)),
            quote!(),
            quote!(),
        ),
        Some(ty) => (
            quote!(len: usize, fill: <#ty as #krate::slot::Slot>::In<'gc>),
            quote!(mc.alloc_items::<#name, _>(__words, len, #krate::Value::from_bits(<#ty as #krate::slot::Item>::store(fill)))),
            quote! {
                fn items(self, mc: &#krate::Mutation<'gc>) -> #krate::Slots<'gc, #ty>;
                /// Returns item `index`, or `None` past the last one. For a single item this is cheaper than `items`.
                fn item(self, mc: &#krate::Mutation<'gc>, index: usize) -> ::core::option::Option<<#ty as #krate::slot::Slot>::Out<'gc>>;
            },
            quote! {
                #[inline]
                fn items(self, mc: &#krate::Mutation<'gc>) -> #krate::Slots<'gc, #ty> {
                    #krate::raw::Raw::item_slots(self, mc)
                }

                #[inline(always)]
                fn item(self, mc: &#krate::Mutation<'gc>, index: usize) -> ::core::option::Option<<#ty as #krate::slot::Slot>::Out<'gc>> {
                    #krate::raw::Raw::load_item::<#ty>(self, mc, index)
                }
            },
        ),
    };
    let fields_trait = format_ident!("{}Fields", name);
    let doc = format!("Field accessors for `Gc<{name}>`.");

    Ok(quote! {
        // The struct only declares the object, so nothing reads its fields. Naming them here avoids the warning about that.
        const _: () = {
            #(let _ = ::core::mem::offset_of!(#name, #field_names);)*
            #(let _ = ::core::mem::offset_of!(#name, #header_names);)*
        };

        impl #krate::Object for #name {
            const DESC: #krate::Desc =
                #krate::Desc::layout::<#name>(&[#(#roles),*], #items_kind).with_index(#indexed).with_records(#records).numbered(<#name as #krate::InGroup>::NUMBER);
        }

        impl #krate::slot::Described for #name {
            const FIELDS: &'static [#krate::slot::FieldLayout] = &[#(#krate::slot::FieldLayout {
                name: #plain_names,
                index: #starts,
                ty: <#types as #krate::slot::Slot>::TYPE,
            }),*];
            const HEADER: &'static [#krate::slot::HeaderLayout] = &[#(#krate::slot::HeaderLayout {
                name: #header_plain,
                part: #header_parts,
            }),*];
            const ITEMS: ::core::option::Option<#krate::slot::FieldType> = #item_type;
        }

        #[allow(dead_code)]
        impl #name {
            #(#(#docs)* #vis const #consts: #krate::Field<#name, #types> = #krate::Field::new(#starts);)*

            #inline
            #[allow(clippy::new_ret_no_self, clippy::too_many_arguments)]
            #vis fn new<'gc>(
                mc: &#krate::Mutation<'gc>,
                #(#field_names: <#types as #krate::slot::Slot>::In<'gc>,)*
                #(#header_names: ::core::primitive::u32,)*
                #params
            ) -> ::core::result::Result<#krate::Gc<'gc, #name>, #krate::OutOfMemory> {
                #[allow(unused_mut)]
                let mut __words = [0u64; #words];
                #(<#types as #krate::slot::Slot>::init(#field_names, &mut __words[const { #starts }..const { #ends }]);)*
                let __header = 0u64 #(| #header_parts.store(#header_names))*;
                #alloc #add_header
            }
        }

        #[doc = #doc]
        #[allow(dead_code)]
        #vis trait #fields_trait<'gc> {
            #(
                #(#docs)*
                fn #field_names(self, mc: &#krate::Mutation<'gc>) -> <#types as #krate::slot::Slot>::Out<'gc>;
                fn #setters(self, mc: &#krate::Mutation<'gc>, value: <#types as #krate::slot::Slot>::In<'gc>);
            )*
            #(
                #(#header_docs)*
                fn #header_names(self, mc: &#krate::Mutation<'gc>) -> ::core::primitive::u32;
            )*
            #(
                fn #set_names(self, mc: &#krate::Mutation<'gc>, value: ::core::primitive::u32);
            )*
            #items_sig
        }

        impl<'gc> #fields_trait<'gc> for #krate::Gc<'gc, #name> {
            #(
                #[inline(always)]
                fn #field_names(self, mc: &#krate::Mutation<'gc>) -> <#types as #krate::slot::Slot>::Out<'gc> {
                    self.get(mc, #name::#consts)
                }

                #[inline(always)]
                fn #setters(self, mc: &#krate::Mutation<'gc>, value: <#types as #krate::slot::Slot>::In<'gc>) {
                    self.set(mc, #name::#consts, value);
                }
            )*
            #(
                #[inline(always)]
                fn #header_names(self, mc: &#krate::Mutation<'gc>) -> ::core::primitive::u32 {
                    self.header_part(mc, #header_parts)
                }
            )*
            #(
                #[inline(always)]
                fn #set_names(self, mc: &#krate::Mutation<'gc>, value: ::core::primitive::u32) {
                    self.set_header_part(mc, #set_parts, value);
                }
            )*
            #items_impl
        }
    })
}
