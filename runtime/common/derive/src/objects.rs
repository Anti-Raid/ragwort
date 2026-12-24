use proc_macro2::{Literal, TokenStream};
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Attribute, Error, GenericArgument, Ident, LitInt, Path, PathArguments, Token, Type, TypePath, Visibility, braced};

/// Names that a field cannot have. They are the methods of `Gc`, which would hide the field's
/// accessors, and the parameters of the constructor.
const RESERVED: [&str; 10] = ["get", "set", "len", "is_empty", "entry", "set_entry", "items", "mc", "fill", "entries"];

fn krate() -> TokenStream {
    quote!(::ragwort_common_types::gc)
}

struct Group {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    base: TokenStream,
    objects: Vec<Object>,
}

struct Object {
    attrs: Vec<Attribute>,
    vis: Visibility,
    name: Ident,
    fields: Vec<Field>,
    header: Vec<HeaderField>,
    items: Option<Slot>,
}

/// A field that lives in the object's header, in the bits that the collector leaves free.
struct HeaderField {
    docs: Vec<Attribute>,
    name: Ident,
    place: HeaderPlace,
    /// Whether the field is declared `mut`, which gives it a setter.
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

struct Field {
    docs: Vec<Attribute>,
    name: Ident,
    slot: Slot,
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Word,
    Value,
    Reference,
    Host,
    Frozen,
    Ephemeron,
}

struct Slot {
    /// The marker type in `ragwort_common_types::gc::slot`.
    path: TokenStream,
    /// The type that a read returns. `input` is the type that a write takes.
    out: TokenStream,
    input: TokenStream,
    class: Class,
}

impl Slot {
    fn new(path: TokenStream, out: TokenStream, input: TokenStream, class: Class) -> Self {
        Self { path, out, input, class }
    }

    fn width(&self) -> usize {
        if self.class == Class::Ephemeron {
            2
        } else {
            1
        }
    }
}

fn keyword(input: ParseStream, word: &str) -> bool {
    input.fork().parse::<Ident>().is_ok_and(|ident| ident == word)
}

impl Parse for Group {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis = input.parse()?;
        if !keyword(input, "kind") {
            return Err(input.error("expected `kind Name;`, naming the group's enum"));
        }
        input.parse::<Ident>()?;
        let name = input.parse()?;
        let krate = krate();
        let base = if input.peek(Token![;]) {
            quote!(#krate::FIRST_TYPE)
        } else if keyword(input, "after") {
            input.parse::<Ident>()?;
            let group: Path = input.parse()?;
            quote!(#group::END)
        } else if keyword(input, "at") {
            input.parse::<Ident>()?;
            let number: LitInt = input.parse()?;
            number.base10_parse::<u16>()?;
            quote!(#number)
        } else {
            return Err(input.error("expected `;`, `after Group;` or `at N;`"));
        };
        input.parse::<Token![;]>()?;
        let mut objects = Vec::new();
        while !input.is_empty() {
            objects.push(input.parse()?);
        }
        if objects.is_empty() {
            return Err(input.error("expected at least one struct"));
        }
        Ok(Self { attrs, vis, name, base, objects })
    }
}

impl Parse for Object {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let attrs = input.call(Attribute::parse_outer)?;
        let vis = input.parse()?;
        input.parse::<Token![struct]>()?;
        let name: Ident = input.parse()?;
        let content;
        braced!(content in input);
        let fields = Punctuated::<Field, Token![,]>::parse_terminated(&content)?.into_iter().collect();
        let mut header: Vec<HeaderField> = Vec::new();
        if keyword(input, "header") {
            input.parse::<Ident>()?;
            let content;
            braced!(content in input);
            header.extend(Punctuated::<HeaderField, Token![,]>::parse_terminated(&content)?);
        }
        let items = if keyword(input, "items") {
            let word: Ident = input.parse()?;
            let slot = slot(&input.parse()?)?;
            if slot.class == Class::Host {
                return Err(Error::new(word.span(), "items can't be hosts"));
            }
            if slot.class == Class::Frozen {
                return Err(Error::new(word.span(), "items can't be frozen"));
            }
            Some(slot)
        } else {
            None
        };
        if input.peek(Token![;]) {
            input.parse::<Token![;]>()?;
        }
        let mut in_bits = 0;
        for field in &header {
            if field.place == HeaderPlace::Bits {
                in_bits += 1;
            } else if items.is_some() {
                return Err(Error::new(field.name.span(), "the header holds the item count here, so only `Bits` is free"));
            }
        }
        if in_bits > 1 || header.len() - in_bits > 1 {
            return Err(Error::new(name.span(), "a header has room for one `Bits` and one `Count` or `Index`"));
        }
        if in_bits == 0 && header.iter().any(|field| field.place == HeaderPlace::Index) {
            return Err(Error::new(name.span(), "an `Index` needs a field in `Bits` that says whether it is one"));
        }
        Ok(Self { attrs, vis, name, fields, header, items })
    }
}

impl Parse for HeaderField {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let docs = input.call(Attribute::parse_outer)?;
        let mutable = input.parse::<Option<Token![mut]>>()?.is_some();
        let name: Ident = input.parse()?;
        if RESERVED.contains(&name.unraw().to_string().as_str()) {
            return Err(Error::new(name.span(), "reserved: a method of `Gc` or a constructor parameter"));
        }
        input.parse::<Token![:]>()?;
        let place: Ident = input.parse()?;
        let place = match place.to_string().as_str() {
            "Bits" => HeaderPlace::Bits,
            "Count" => HeaderPlace::Count,
            "Index" => HeaderPlace::Index,
            _ => return Err(Error::new(place.span(), "expected Bits, Count or Index")),
        };
        Ok(Self { docs, name, place, mutable })
    }
}

impl Parse for Field {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let docs = input.call(Attribute::parse_outer)?;
        if let Some(attr) = docs.iter().find(|attribute| !attribute.path().is_ident("doc")) {
            return Err(Error::new_spanned(attr, "only doc comments go on fields"));
        }
        if input.peek(Token![pub]) {
            return Err(input.error("fields take their object's visibility"));
        }
        let name: Ident = input.parse()?;
        if RESERVED.contains(&name.unraw().to_string().as_str()) {
            return Err(Error::new(name.span(), "reserved: a method of `Gc` or a constructor parameter"));
        }
        input.parse::<Token![:]>()?;
        Ok(Self { docs, name, slot: slot(&input.parse()?)? })
    }
}

fn slot(ty: &Type) -> syn::Result<Slot> {
    fn err(ty: &Type) -> Error {
        let kinds = "Value, Member<T>, Weak<T>, Tagged, Host<T>, AnyHost, Frozen<T>, Ephemeron, u64, i64, u32, f64 or bool";
        Error::new_spanned(ty, format!("expected {kinds}"))
    }
    let krate = krate();
    let Type::Path(TypePath { qself: None, path }) = ty else { return Err(err(ty)) };
    let [segment] = &path.segments.iter().collect::<Vec<_>>()[..] else { return Err(err(ty)) };
    if path.leading_colon.is_some() {
        return Err(err(ty));
    }
    let arg = match &segment.arguments {
        PathArguments::None => None,
        PathArguments::AngleBracketed(bracketed) => match &bracketed.args.iter().collect::<Vec<_>>()[..] {
            [GenericArgument::Type(inner)] => Some(inner),
            _ => return Err(err(ty)),
        },
        PathArguments::Parenthesized(_) => return Err(err(ty)),
    };
    let ident = &segment.ident;
    let value = quote!(#krate::Value<'gc>);
    Ok(match (ident.to_string().as_str(), arg) {
        ("Value", None) => Slot::new(quote!(#krate::slot::Value), value.clone(), value, Class::Value),
        ("u64" | "i64" | "u32" | "f64" | "bool", None) => {
            Slot::new(quote!(#krate::slot::#ident), quote!(::core::primitive::#ident), quote!(::core::primitive::#ident), Class::Word)
        }
        ("Member" | "Weak", Some(inner)) => {
            let out = quote!(::core::option::Option<#krate::Gc<'gc, #inner>>);
            Slot::new(quote!(#krate::slot::#ident<#inner>), out.clone(), out, Class::Reference)
        }
        ("Tagged", None) => {
            let out = quote!((::core::option::Option<#value>, ::core::primitive::u32));
            Slot::new(quote!(#krate::slot::Tagged), out.clone(), out, Class::Reference)
        }
        ("Host", Some(inner)) => {
            let out = quote!(::core::option::Option<#krate::HostRef<'gc, #inner>>);
            Slot::new(quote!(#krate::slot::Host<#inner>), out.clone(), out, Class::Host)
        }
        ("AnyHost", None) => {
            let out = quote!(::core::option::Option<#krate::AnyHostRef<'gc>>);
            Slot::new(quote!(#krate::slot::AnyHost), out.clone(), out, Class::Host)
        }
        ("Frozen", Some(inner)) => Slot::new(
            quote!(#krate::slot::Frozen<#inner>),
            quote!(::core::option::Option<&'gc #inner>),
            quote!(#krate::FrozenRef<'gc, #inner>),
            Class::Frozen,
        ),
        ("Ephemeron", None) => Slot::new(
            quote!(#krate::slot::Ephemeron),
            quote!(::core::option::Option<(#value, #value)>),
            quote!((#value, #value)),
            Class::Ephemeron,
        ),
        _ => return Err(err(ty)),
    })
}

pub(crate) fn expand(input: TokenStream) -> syn::Result<TokenStream> {
    let group: Group = syn::parse2(input)?;
    let krate = krate();
    let Group { attrs, vis, name: kind, base, objects } = &group;
    let count = u16::try_from(objects.len()).map_err(|_| Error::new(kind.span(), "too many types"))?;
    let names: Vec<&Ident> = objects.iter().map(|object| &object.name).collect();
    let numbers: Vec<Literal> = (0..count).map(Literal::u16_unsuffixed).collect();
    let count = Literal::u16_unsuffixed(count);
    let mut out = quote! {
        #(#attrs)*
        #[derive(Clone, Copy, PartialEq, Debug)]
        #[allow(dead_code)]
        #vis enum #kind<'gc> {
            #(#names(#krate::Gc<'gc, #names>),)*
        }

        #[allow(dead_code)]
        impl #kind<'_> {
            /// The type number of the group's first type.
            pub const BASE: u16 = #base;
            /// One past the last type number of the group. A group declared `after` this group starts here.
            pub const END: u16 = Self::BASE + #count;
            /// The collector's descriptor of each of the group's types, in order.
            pub const DESCS: &'static [&'static #krate::Desc] = &[#(&<#names as #krate::Object>::DESC),*];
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
    };
    for (object, number) in objects.iter().zip(&numbers) {
        out.extend(expand_object(object, kind, number)?);
    }
    Ok(out)
}

fn expand_object(object: &Object, kind: &Ident, number: &Literal) -> syn::Result<TokenStream> {
    let krate = krate();
    let Object { attrs, vis, name, fields, header, items } = object;
    let mut seen = std::collections::HashSet::new();
    for field in fields {
        let base = field.name.unraw().to_string();
        for method in [base.clone(), format!("set_{base}")] {
            if !seen.insert(method.clone()) {
                return Err(Error::new(field.name.span(), format!("`{method}` would be generated twice")));
            }
        }
    }
    for field in header {
        let base = field.name.unraw().to_string();
        let mut methods = vec![base.clone()];
        if field.mutable {
            methods.push(format!("set_{base}"));
        }
        for method in methods {
            if !seen.insert(method.clone()) {
                return Err(Error::new(field.name.span(), format!("`{method}` would be generated twice")));
            }
        }
    }

    let mut at = 0;
    let mut starts = Vec::new();
    for field in fields {
        starts.push(at);
        at += field.slot.width();
    }
    let words = Literal::usize_unsuffixed(at);
    let roles = fields.iter().map(|field| {
        let path = &field.slot.path;
        quote!(<#path as #krate::slot::Slot>::ROLE)
    });
    let items_kind = match items {
        None => quote!(#krate::Items::None),
        Some(Slot { class: Class::Ephemeron, .. }) => quote!(#krate::Items::Ephemerons),
        Some(Slot { path, .. }) => quote!(<#path as #krate::slot::Item>::ITEMS),
    };

    let item_type = match items {
        None => quote!(::core::option::Option::None),
        Some(Slot { path, .. }) => quote!(::core::option::Option::Some(<#path as #krate::slot::Slot>::TYPE)),
    };

    let field_names: Vec<&Ident> = fields.iter().map(|field| &field.name).collect();
    let plain_names: Vec<String> = fields.iter().map(|field| field.name.unraw().to_string()).collect();
    let consts: Vec<Ident> = fields.iter().map(|field| format_ident!("{}", field.name.unraw().to_string().to_uppercase(), span = field.name.span())).collect();
    let setters: Vec<Ident> = fields.iter().map(|field| format_ident!("set_{}", field.name.unraw(), span = field.name.span())).collect();
    let paths: Vec<&TokenStream> = fields.iter().map(|field| &field.slot.path).collect();
    let outs: Vec<&TokenStream> = fields.iter().map(|field| &field.slot.out).collect();
    let inputs: Vec<&TokenStream> = fields.iter().map(|field| &field.slot.input).collect();
    let docs: Vec<&Vec<Attribute>> = fields.iter().map(|field| &field.docs).collect();
    let indices: Vec<Literal> = starts.iter().map(|&start| Literal::usize_unsuffixed(start)).collect();
    let ends: Vec<Literal> = fields.iter().zip(&starts).map(|(field, &start)| Literal::usize_unsuffixed(start + field.slot.width())).collect();

    let header_names: Vec<&Ident> = header.iter().map(|field| &field.name).collect();
    let header_plain: Vec<String> = header.iter().map(|field| field.name.unraw().to_string()).collect();
    let header_parts: Vec<TokenStream> = header.iter().map(|field| field.place.part()).collect();
    let header_docs: Vec<&Vec<Attribute>> = header.iter().map(|field| &field.docs).collect();
    let indexed = header.iter().any(|field| field.place == HeaderPlace::Index);
    let mut set_names = Vec::new();
    let mut set_parts = Vec::new();
    for field in header {
        if field.mutable {
            set_names.push(format_ident!("set_{}", field.name.unraw(), span = field.name.span()));
            set_parts.push(field.place.part());
        }
    }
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
    let (params, alloc, items_sig, items_impl) = match items {
        None => (quote!(), quote!(mc.alloc_headed::<#name, #words>(__words, __header)), quote!(), quote!()),
        Some(Slot { class: Class::Ephemeron, .. }) => (
            quote!(entries: usize),
            quote!(mc.alloc_items::<#name, #words>(__words, entries.saturating_mul(2), #krate::Value::BROKEN)),
            quote!(),
            quote!(),
        ),
        Some(Slot { path, input, .. }) => (
            quote!(len: usize, fill: #input),
            quote!(mc.alloc_items::<#name, #words>(__words, len, #krate::Value::from_bits(<#path as #krate::slot::Item>::store(fill)))),
            quote!(fn items(self, mc: &#krate::Mutation<'gc>) -> #krate::Slots<'gc, #path>;),
            quote! {
                #[inline]
                fn items(self, mc: &#krate::Mutation<'gc>) -> #krate::Slots<'gc, #path> {
                    #krate::raw::Raw::item_slots(self, mc)
                }
            },
        ),
    };
    let fields_trait = format_ident!("{}Fields", name);
    let doc = format!("Field accessors for `Gc<{name}>`.");

    Ok(quote! {
        #(#attrs)*
        #[allow(dead_code)]
        #vis struct #name;

        impl #krate::Object for #name {
            const DESC: #krate::Desc =
                #krate::Desc::layout::<#name>(&[#(#roles),*], #items_kind).with_index(#indexed).numbered(#kind::BASE + #number);
        }

        impl #krate::slot::Described for #name {
            const FIELDS: &'static [#krate::slot::FieldLayout] = &[#(#krate::slot::FieldLayout {
                name: #plain_names,
                index: #indices,
                ty: <#paths as #krate::slot::Slot>::TYPE,
            }),*];
            const HEADER: &'static [#krate::slot::HeaderLayout] = &[#(#krate::slot::HeaderLayout {
                name: #header_plain,
                part: #header_parts,
            }),*];
            const ITEMS: ::core::option::Option<#krate::slot::FieldType> = #item_type;
        }

        #[allow(dead_code)]
        impl #name {
            #(#(#docs)* #vis const #consts: #krate::Field<#name, #paths> = #krate::Field::new(#indices);)*

            #inline
            #[allow(clippy::new_ret_no_self, clippy::too_many_arguments)]
            #vis fn new<'gc>(
                mc: &#krate::Mutation<'gc>,
                #(#field_names: #inputs,)*
                #(#header_names: ::core::primitive::u32,)*
                #params
            ) -> ::core::result::Result<#krate::Gc<'gc, #name>, #krate::OutOfMemory> {
                #[allow(unused_mut)]
                let mut __words = [0u64; #words];
                #(<#paths as #krate::slot::Slot>::init(#field_names, &mut __words[#indices..#ends]);)*
                let __header = 0u64 #(| #header_parts.store(#header_names))*;
                #alloc #add_header
            }
        }

        #[doc = #doc]
        #[allow(dead_code)]
        #vis trait #fields_trait<'gc> {
            #(
                #(#docs)*
                fn #field_names(self, mc: &#krate::Mutation<'gc>) -> #outs;
                fn #setters(self, mc: &#krate::Mutation<'gc>, value: #inputs);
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
                fn #field_names(self, mc: &#krate::Mutation<'gc>) -> #outs {
                    self.get(mc, #name::#consts)
                }

                #[inline(always)]
                fn #setters(self, mc: &#krate::Mutation<'gc>, value: #inputs) {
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
