use std::collections::HashSet;

use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::{Data, DeriveInput, Error, Fields, GenericParam, Ident, LitStr, Path, Token, Visibility};

/// What `#[builtin(..)]` says of a struct.
struct Options {
    name: LitStr,
    sealed: bool,
    identity: bool,
    omit_constructor: bool,
    /// The operation of the struct's group that a program makes instances with.
    constructor: Option<Path>,
    /// The path of `ragwort_vm_core`, or of a module that exports what the generated code names.
    core: TokenStream,
}

impl Parse for Options {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut name = None;
        let mut sealed = false;
        let mut identity = false;
        let mut omit_constructor = false;
        let mut constructor = None;
        let mut core = None;
        while !input.is_empty() {
            // `crate` is a keyword.
            let key = input.call(Ident::parse_any)?;
            if key == "name" {
                input.parse::<Token![=]>()?;
                if name.is_some() {
                    return Err(Error::new(key.span(), "written twice"));
                }
                name = Some(input.parse()?);
            } else if key == "constructor" {
                input.parse::<Token![=]>()?;
                if constructor.is_some() {
                    return Err(Error::new(key.span(), "written twice"));
                }
                constructor = Some(input.parse::<Path>()?);
            } else if key == "crate" {
                input.parse::<Token![=]>()?;
                if core.is_some() {
                    return Err(Error::new(key.span(), "written twice"));
                }
                core = Some(input.parse::<Path>()?);
            } else if key == "sealed" {
                sealed = true;
            } else if key == "identity" {
                identity = true;
            } else if key == "omit_constructor" {
                omit_constructor = true;
            } else {
                return Err(Error::new(key.span(), "a struct has `name`, `constructor`, `sealed`, `identity`, `omit_constructor` and `crate`"));
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        let Some(name) = name else {
            return Err(input.error("the struct has no `name`"));
        };
        let core = match core {
            Some(path) => quote!(#path),
            None => quote!(::ragwort_vm_core),
        };
        Ok(Options { name, sealed, identity, omit_constructor, constructor, core })
    }
}

impl Options {
    /// Returns the options of the struct `item`.
    fn of(item: &DeriveInput) -> syn::Result<Options> {
        let mut found = None;
        for attribute in &item.attrs {
            if attribute.path().is_ident("builtin") {
                if found.is_some() {
                    return Err(Error::new_spanned(attribute, "a struct has one `#[builtin(..)]`"));
                }
                found = Some(attribute.parse_args::<Options>()?);
            }
        }
        match found {
            Some(options) => Ok(options),
            None => Err(Error::new_spanned(&item.ident, "write `#[builtin(name = \"..\")]` on the struct")),
        }
    }
}

/// The name that `#[field(name = "..")]` gives a field.
struct Renamed(LitStr);

impl Parse for Renamed {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let key: Ident = input.parse()?;
        if key != "name" {
            return Err(Error::new(key.span(), "a field has `name`"));
        }
        input.parse::<Token![=]>()?;
        Ok(Renamed(input.parse()?))
    }
}

/// A field of the struct.
struct Field {
    ident: Ident,
    visibility: Visibility,
    /// The name that a program reads the field by.
    name: String,
    /// A program may assign the field.
    mutable: bool,
    /// Only Rust writes the field.
    host_written: bool,
    /// No program sees the field.
    private: bool,
}

impl Field {
    /// Returns the field `written`.
    fn of(written: &syn::Field) -> syn::Result<Field> {
        let Some(ident) = &written.ident else {
            return Err(Error::new_spanned(written, "a field has a name"));
        };
        let text = ident.to_string();
        let plain = text.strip_prefix("r#").unwrap_or(&text);
        let mut field = Field {
            ident: ident.clone(),
            visibility: written.vis.clone(),
            name: plain.replace('_', "-"),
            mutable: false,
            host_written: false,
            private: false,
        };
        if plain == "get" || plain == "instance" || plain == "value" {
            return Err(Error::new_spanned(ident, "the view of the struct has a function of this name"));
        }
        for attribute in &written.attrs {
            let path = attribute.path();
            if path.is_ident("mutable") {
                attribute.meta.require_path_only()?;
                field.mutable = true;
            } else if path.is_ident("host_written") {
                attribute.meta.require_path_only()?;
                field.host_written = true;
            } else if path.is_ident("private") {
                attribute.meta.require_path_only()?;
                field.private = true;
            } else if path.is_ident("field") {
                field.name = attribute.parse_args::<Renamed>()?.0.value();
            }
        }
        if field.mutable && field.host_written {
            return Err(Error::new_spanned(ident, "a program can't assign a field that only Rust writes: write one of `#[mutable]` and `#[host_written]`"));
        }
        Ok(field)
    }

    /// Returns whether Rust code may write the field after the struct is made. The compiler takes any other field for a constant.
    fn is_written(&self) -> bool {
        self.mutable || self.host_written
    }

    /// Returns the expression of the field's `FieldFlags`. `core` is the path of `ragwort_vm_core`.
    fn flags(&self, core: &TokenStream) -> TokenStream {
        let flags = quote!(#core::structs::FieldFlags);
        let mut bits = quote!(0);
        if self.is_written() {
            bits = quote!(#bits | #flags::MUTABLE.bits());
        }
        if self.host_written {
            bits = quote!(#bits | #flags::HOST_WRITTEN.bits());
        }
        if self.private {
            bits = quote!(#bits | #flags::PRIVATE.bits());
        }
        quote!(#flags::from_bits_truncate(#bits))
    }
}

pub(crate) fn expand(input: TokenStream) -> Result<TokenStream, Error> {
    let item: DeriveInput = syn::parse2(input)?;
    let Data::Struct(data) = &item.data else {
        return Err(Error::new_spanned(&item.ident, "a builtin struct is a struct with named fields"));
    };
    let written = match &data.fields {
        Fields::Named(named) => Some(&named.named),
        Fields::Unit => None,
        Fields::Unnamed(unnamed) => return Err(Error::new_spanned(unnamed, "a builtin struct has named fields")),
    };
    let mut fields = Vec::new();
    let mut names = HashSet::new();
    if let Some(written) = written {
        for field in written {
            let field = Field::of(field)?;
            // Two Rust names can give one name, as `low_key` and a field renamed to `low-key`.
            if !names.insert(field.name.clone()) {
                return Err(Error::new_spanned(&field.ident, format!("two fields have the name `{}`", field.name)));
            }
            fields.push(field);
        }
    }
    // The struct has the lifetime of the arena, or no parameter if it has no fields.
    let mut arena = None;
    for parameter in &item.generics.params {
        match parameter {
            GenericParam::Lifetime(lifetime) if arena.is_none() => arena = Some(lifetime.lifetime.clone()),
            _ => return Err(Error::new_spanned(parameter, "a builtin struct has one parameter, the lifetime of the arena")),
        }
    }
    let options = Options::of(&item)?;
    let core = &options.core;
    let structs = quote!(#core::structs);
    let name = &item.ident;
    let visibility = &item.vis;
    let view = format_ident!("{name}Ref");
    // With a lifetime on the struct, its functions use that lifetime. Without one, each function has its own.
    let (gc, on_struct, on_function, with_gc) = match &arena {
        Some(lifetime) => (quote!(#lifetime), quote!(<#lifetime>), quote!(), quote!(<#lifetime>)),
        None => (quote!('gc), quote!(), quote!(<'gc>), quote!()),
    };
    let mut type_bits = quote!(0);
    if options.sealed {
        type_bits = quote!(#type_bits | #structs::TypeFlags::SEALED.bits());
    }
    if options.identity {
        type_bits = quote!(#type_bits | #structs::TypeFlags::IDENTITY.bits());
    }
    // A constructor of a program stores every field, and it must not store one that only Rust sees or writes.
    // Nor does a program store the fields past the operation that makes the instances.
    let mut omits = options.omit_constructor || options.constructor.is_some();
    for field in &fields {
        if field.private || field.host_written {
            omits = true;
        }
    }
    if omits {
        type_bits = quote!(#type_bits | #structs::TypeFlags::OMIT_CONSTRUCTOR.bits());
    }
    let mut declared_fields = Vec::new();
    let mut idents = Vec::new();
    let mut positions = Vec::new();
    let mut accessors = Vec::new();
    for (position, field) in fields.iter().enumerate() {
        let Field { ident, visibility, name: text, .. } = field;
        let flags = field.flags(core);
        declared_fields.push(quote!(#structs::BuiltinField { name: #text, flags: #flags }));
        idents.push(ident);
        positions.push(position);
        let reads = format!("Returns the field `{text}`.");
        accessors.push(quote! {
            #[doc = #reads]
            #[inline]
            #visibility fn #ident(self, mc: &#core::gc::Mutation<#gc>) -> #core::gc::Value<#gc> {
                #core::objects::StructFields::items(self.made, mc).get(#position)
            }
        });
        if field.is_written() {
            let plain = ident.to_string();
            let setter = format_ident!("set_{}", plain.strip_prefix("r#").unwrap_or(&plain));
            let writes = format!("Sets the field `{text}` to `value`.");
            accessors.push(quote! {
                #[doc = #writes]
                #[inline]
                #visibility fn #setter(self, mc: &#core::gc::Mutation<#gc>, value: #core::gc::Value<#gc>) {
                    #core::objects::StructFields::items(self.made, mc).set(mc, #position, value);
                }
            });
        }
    }
    // A struct without fields reads nothing.
    let all = if fields.is_empty() {
        quote! {
            /// Returns the declared fields. The struct has none.
            pub fn get(self) -> #name #with_gc {
                #name {}
            }
        }
    } else {
        quote! {
            /// Returns the declared fields.
            pub fn get(self, mc: &#core::gc::Mutation<#gc>) -> #name #with_gc {
                let fields = #core::objects::StructFields::items(self.made, mc);
                #name { #(#idents: fields.get(#positions)),* }
            }
        }
    };
    let constructor = match &options.constructor {
        Some(operation) => quote!(::core::option::Option::Some(#structs::Constructor::of(&#operation, #operation as u16))),
        None => quote!(::core::option::Option::None),
    };
    let scheme_name = &options.name;
    let (impl_generics, type_generics, where_clause) = item.generics.split_for_impl();
    let view_doc = format!("An instance of the builtin struct [`{name}`], or of a subtype of it. The declared fields come first.");
    Ok(quote! {
        impl #impl_generics #structs::Declaration for #name #type_generics #where_clause {
            const NAME: &'static str = #scheme_name;
            const FIELDS: &'static [#structs::BuiltinField] = &[#(#declared_fields),*];
            const FLAGS: #structs::TypeFlags = #structs::TypeFlags::from_bits_truncate(#type_bits);
            const CONSTRUCTOR: ::core::option::Option<#structs::Constructor> = #constructor;
        }

        // A group need not use every struct in every way.
        #[allow(dead_code)]
        impl #on_struct #name #with_gc {
            /// The declaration of the struct, with the id that its group gives it.
            pub const DECLARED: &'static #structs::BuiltinStruct = <#view<'static> as #structs::Grouped>::DECLARED;

            /// Returns the arena's type object of the struct, and makes it on first use.
            pub fn kind #on_function(mc: &#core::gc::Mutation<#gc>) -> ::core::result::Result<#core::gc::Gc<#gc, #core::objects::StructType>, #core::Fault> {
                #structs::Structs(mc).builtin(Self::DECLARED)
            }

            /// Makes an instance with these fields.
            pub fn make #on_function(self, mc: &#core::gc::Mutation<#gc>) -> ::core::result::Result<#view<#gc>, #core::Fault> {
                let made = #structs::Structs(mc).make_builtin(Self::DECLARED, &[#(self.#idents),*])?;
                ::core::result::Result::Ok(#view { made })
            }

            /// Returns `value` as an instance of the struct or of a subtype of it, or `None` if it is not one.
            #[inline]
            pub fn of #on_function(mc: &#core::gc::Mutation<#gc>, value: #core::gc::Value<#gc>) -> ::core::option::Option<#view<#gc>> {
                let made = #structs::Structs(mc).builtin_of(value, Self::DECLARED)?;
                ::core::option::Option::Some(#view { made })
            }
        }

        #[doc = #view_doc]
        #[derive(Clone, Copy)]
        #visibility struct #view<'gc> {
            made: #core::gc::Gc<'gc, #core::objects::Struct>,
        }

        // A group need not use every struct in every way.
        #[allow(dead_code)]
        impl<#gc> #view<#gc> {
            /// Returns the instance.
            #[inline]
            pub fn instance(self) -> #core::gc::Gc<#gc, #core::objects::Struct> {
                self.made
            }

            /// Returns the instance as a value.
            #[inline]
            pub fn value(self, mc: &#core::gc::Mutation<#gc>) -> #core::gc::Value<#gc> {
                #core::gc::Value::object(mc, self.made)
            }

            #all

            #(#accessors)*
        }
    })
}
