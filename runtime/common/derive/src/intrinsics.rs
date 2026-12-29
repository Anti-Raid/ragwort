use std::collections::HashSet;

use proc_macro2::TokenStream;
use quote::{ToTokens, format_ident, quote};
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Data, DeriveInput, Error, Expr, Fields, Ident, LitStr, Path, Token};

/// What `#[op(..)]` says of an operation: `"name", arity`, then the flags, then `key = value` pairs.
struct Written {
    name: LitStr,
    arity: Expr,
    flags: Vec<Ident>,
    rule: Option<Path>,
    makes: Option<Ident>,
    returns: Option<Expr>,
    needs_all: Option<Expr>,
    needs_first: Option<Expr>,
    test: Option<Expr>,
}

/// Stores `value` in `place`, which `key` names. Fails if the key is written twice.
fn once<T>(key: &Ident, place: &mut Option<T>, value: T) -> syn::Result<()> {
    if place.is_some() {
        return Err(Error::new(key.span(), "written twice"));
    }
    *place = Some(value);
    Ok(())
}

impl Parse for Written {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let name: LitStr = input.parse()?;
        input.parse::<Token![,]>()?;
        let arity: Expr = input.parse()?;
        let mut written = Written { name, arity, flags: Vec::new(), rule: None, makes: None, returns: None, needs_all: None, needs_first: None, test: None };
        while !input.is_empty() {
            input.parse::<Token![,]>()?;
            if input.is_empty() {
                break;
            }
            if !input.peek2(Token![=]) {
                if !written.flags.is_empty() {
                    return Err(input.error("the flags are written once, as `A | B`"));
                }
                written.flags.extend(Punctuated::<Ident, Token![|]>::parse_separated_nonempty(input)?);
                continue;
            }
            let key: Ident = input.parse()?;
            input.parse::<Token![=]>()?;
            if key == "rule" {
                once(&key, &mut written.rule, input.parse()?)?;
            } else if key == "makes" {
                once(&key, &mut written.makes, input.parse()?)?;
            } else if key == "returns" {
                once(&key, &mut written.returns, input.parse()?)?;
            } else if key == "needs_all" {
                once(&key, &mut written.needs_all, input.parse()?)?;
            } else if key == "needs_first" {
                once(&key, &mut written.needs_first, input.parse()?)?;
            } else if key == "test" {
                once(&key, &mut written.test, input.parse()?)?;
            } else {
                return Err(Error::new(key.span(), "an operation has `rule`, `makes`, `returns`, `needs_all`, `needs_first` and `test`"));
            }
        }
        if let (Some(_), Some(first)) = (&written.needs_all, &written.needs_first) {
            return Err(Error::new_spanned(first, "an operation has `needs_all` or `needs_first`, not both"));
        }
        Ok(written)
    }
}

/// An area's dispatch function, and whether it takes a generic `B: crate::IntrinsicBackend`.
#[derive(Clone)]
struct AreaSpec {
    path: Path,
    backend: bool,
}

impl Parse for AreaSpec {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let path: Path = input.parse()?;
        let mut backend = false;
        if input.peek(Token![,]) {
            input.parse::<Token![,]>()?;
            let flag: Ident = input.parse()?;
            if flag != "backend" {
                return Err(Error::new(flag.span(), "expected `backend`"));
            }
            backend = true;
        }
        Ok(AreaSpec { path, backend })
    }
}

/// An operation: a variant, the function of its area, and what is written on it.
struct Operation {
    variant: Ident,
    area: AreaSpec,
    written: Written,
}

impl Operation {
    /// Returns the operation of `variant`. `area` is the function of the area that the variants before it started, if any.
    fn of(variant: &syn::Variant, area: &mut Option<AreaSpec>) -> syn::Result<Operation> {
        if !matches!(variant.fields, Fields::Unit) {
            return Err(Error::new_spanned(&variant.fields, "an operation has no fields"));
        }
        if let Some((_, value)) = &variant.discriminant {
            return Err(Error::new_spanned(value, "the number of an operation is its position"));
        }
        let mut found = None;
        for attribute in &variant.attrs {
            if attribute.path().is_ident("area") {
                *area = Some(attribute.parse_args::<AreaSpec>()?);
                continue;
            }
            if !attribute.path().is_ident("op") {
                continue;
            }
            if found.is_some() {
                return Err(Error::new_spanned(attribute, "an operation has one `#[op(..)]`"));
            }
            found = Some(attribute.parse_args::<Written>()?);
        }
        let Some(written) = found else {
            return Err(Error::new_spanned(&variant.ident, "write `#[op(\"name\", arity)]` on the operation"));
        };
        let Some(area) = area.clone() else {
            return Err(Error::new_spanned(&variant.ident, "write `#[area(Area::run)]` on the first operation"));
        };
        Ok(Operation { variant: variant.ident.clone(), area, written })
    }

    /// Returns the metadata entry in `DEFS` for this operation.
    fn entry(&self) -> TokenStream {
        let core = quote!(::ragwort_common_core);
        let Written { name, arity, flags, rule, makes, returns, needs_all, needs_first, test } = &self.written;
        let traits = quote!(#core::Traits::from_bits_truncate(0 #(| #core::Traits::#flags.bits())*));
        let mut entry = quote!(crate::Def::new(#name, #arity, #traits));
        if let Some(rule) = rule {
            entry = quote!(#entry.with_rule(#rule));
        }
        if let Some(made) = makes {
            entry = quote!(#entry.with_kind(#core::kind::Kind::#made));
        }
        if let Some(kinds) = returns {
            entry = quote!(#entry.with_returns(#kinds));
        }
        if let Some(kinds) = needs_all {
            entry = quote!(#entry.with_needs(crate::Needs::All(#kinds)));
        }
        if let Some(kinds) = needs_first {
            entry = quote!(#entry.with_needs(crate::Needs::First(#kinds)));
        }
        if let Some(test) = test {
            entry = quote!(#entry.with_test(#test));
        }
        entry
    }

    /// Returns the implementation of `crate::Direct` for this operation, whose number is `number`.
    fn direct(&self, item: &Ident, number: u16, area: usize) -> TokenStream {
        let core = quote!(::ragwort_common_core);
        let arity = &self.written.arity;
        let variant = &self.variant;
        let wrapper = Wrappers::name(area);
        let backend = self.area.backend.then(|| quote!(B,));
        quote! {
            impl crate::Direct for crate::Operation<#number> {
                const INTRINSIC: #item = #item::#variant;
                const ARITY: i64 = #arity;

                #[inline(always)]
                fn run<'gc, B: crate::IntrinsicBackend>(
                    mc: &#core::gc::Mutation<'gc>,
                    fuel: &mut #core::Fuel,
                    fault: &mut #core::Fault,
                    args: &[#core::gc::Value<'gc>],
                ) -> #core::gc::Value<'gc> {
                    #item::#wrapper::<#backend #number, { #arity }>(mc, fuel, fault, args)
                }
            }
        }
    }

    /// Returns the entry point of this operation in the table of `entry::<B>()`.
    fn entry_point(&self, item: &Ident, area: usize) -> TokenStream {
        let arity = &self.written.arity;
        let variant = &self.variant;
        let wrapper = Wrappers::name(area);
        let backend = self.area.backend.then(|| quote!(B,));
        quote!(#item::#wrapper::<#backend { #item::#variant as u16 }, { #arity }>)
    }
}

/// The functions that run the operations of one area.
struct Wrappers;

impl Wrappers {
    /// Returns the name of the function of area `area`.
    fn name(area: usize) -> Ident {
        format_ident!("call_{area}")
    }

    /// Returns the function of area `area` of `item`, whose operations `spec` runs. It checks the count and calls `spec.path`
    /// itself, so that it holds the code of one area. Each area has its own function because a build without
    /// optimizations copies the code that they inline into every operation.
    fn of(item: &Ident, area: usize, spec: &AreaSpec) -> TokenStream {
        let core = quote!(::ragwort_common_core);
        let entry = quote!(crate::Entry);
        let path = &spec.path;
        let wrapper = Wrappers::name(area);
        let backend_param = spec.backend.then(|| quote!(B: crate::IntrinsicBackend,));
        let call_path = if spec.backend { quote!(#path::<B>) } else { quote!(#path) };
        // `OP` is a constant, so the operation is found when the function is compiled.
        let of = quote!(let op = const { #item::ALL[OP as usize] };);
        let context = quote!(&mut #core::HostContext { mc, fuel });
        let leading = quote! {
            mc: &#core::gc::Mutation<'gc>,
            fuel: &mut #core::Fuel,
            fault: &mut #core::Fault,
        };
        quote! {
            /// Runs the operation `OP`, whose encoded arity is `ARITY`, on a slice of arguments.
            #[inline(never)]
            fn #wrapper<'gc, #backend_param const OP: u16, const ARITY: i64>(#leading args: &[#core::gc::Value<'gc>]) -> #core::gc::Value<'gc> {
                if !#entry::accepts(ARITY, args.len() as u64) {
                    return #entry::failed(fault, #core::Fault::Arity);
                }
                #of
                if #entry::in_arrays(ARITY) {
                    // An array has its length in its type, so the operation is compiled for each number of arguments.
                    let result = match *args {
                        [first] => #call_path(op, #context, [first]),
                        [first, second] => #call_path(op, #context, [first, second]),
                        [first, second, third] => #call_path(op, #context, [first, second, third]),
                        _ => ::core::result::Result::Err(#core::Fault::Arity),
                    };
                    return #entry::returned(result, fault);
                }
                #entry::returned(#call_path(op, #context, args), fault)
            }

        }
    }
}

pub(crate) fn expand(input: TokenStream) -> Result<TokenStream, Error> {
    let item: DeriveInput = syn::parse2(input)?;
    let Data::Enum(data) = &item.data else {
        return Err(Error::new_spanned(&item.ident, "the intrinsics are an enum, with a variant for each operation"));
    };
    if !item.generics.params.is_empty() {
        return Err(Error::new_spanned(&item.generics, "the intrinsics can't be generic"));
    }
    if data.variants.is_empty() {
        return Err(Error::new_spanned(&item.ident, "the intrinsics have at least one operation"));
    }
    let Ok(count) = u16::try_from(data.variants.len()) else {
        return Err(Error::new_spanned(&item.ident, "more operations than a `u16` counts"));
    };
    let name = &item.ident;
    let mut area = None;
    let mut operations = Vec::new();
    for variant in &data.variants {
        operations.push(Operation::of(variant, &mut area)?);
    }
    let mut names = HashSet::new();
    let mut variants = Vec::new();
    let mut numbers = Vec::new();
    let mut texts = Vec::new();
    // The areas, in the order of their first operations. An area's operations need not be next to each other.
    let mut areas: Vec<&AreaSpec> = Vec::new();
    let mut entries = Vec::new();
    let mut entry_points = Vec::new();
    let mut exports = Vec::new();
    let mut directs = Vec::new();
    for (number, operation) in operations.iter().enumerate() {
        if !names.insert(operation.written.name.value()) {
            return Err(Error::new_spanned(&operation.written.name, "two operations have this name"));
        }
        variants.push(&operation.variant);
        numbers.push(number as u16);
        texts.push(&operation.written.name);
        let wanted = operation.area.path.to_token_stream().to_string();
        let area = match areas.iter().position(|spec| spec.path.to_token_stream().to_string() == wanted) {
            Some(area) => {
                if areas[area].backend != operation.area.backend {
                    return Err(Error::new_spanned(&operation.area.path, "area backend flag disagrees with earlier declaration"));
                }
                area
            }
            None => {
                areas.push(&operation.area);
                areas.len() - 1
            }
        };
        entries.push(operation.entry());
        exports.push(LitStr::new(&format!("gci_{}", operation.written.name.value()), operation.written.name.span()));
        directs.push(operation.direct(name, number as u16, area));
        entry_points.push(operation.entry_point(name, area));
    }
    let mut wrappers = Vec::new();
    for (area, spec) in areas.iter().enumerate() {
        wrappers.push(Wrappers::of(name, area, spec));
    }
    let total = usize::from(count);
    Ok(quote! {
        impl #name {
            /// The number of operations.
            pub const COUNT: usize = #total;

            /// All operations, in the order of their numbers.
            pub const ALL: [#name; #total] = [#(#name::#variants),*];

            /// Returns the number of this operation, which an instruction holds.
            #[inline(always)]
            pub const fn to_u16(self) -> u16 {
                self as u16
            }

            /// Returns the operation numbered `number`, or `None` if there is none.
            #[inline(always)]
            pub const fn from_u16(number: u16) -> ::core::option::Option<#name> {
                match number {
                    #(#numbers => ::core::option::Option::Some(#name::#variants),)*
                    _ => ::core::option::Option::None,
                }
            }

            /// Returns the operation named `name` in Scheme, or `None` if there is none.
            pub fn find(name: &str) -> ::core::option::Option<#name> {
                match name {
                    #(#texts => ::core::option::Option::Some(#name::#variants),)*
                    _ => ::core::option::Option::None,
                }
            }

            /// Returns the declaration of this operation.
            #[inline]
            pub fn def(self) -> &'static crate::Def {
                // A `static` holds the metadata table, compiled once in this crate.
                static DEFS: [crate::Def; #total] = [#(#entries),*];
                &DEFS[self as usize]
            }

            /// Returns the entry point of this operation for backend `B`, for a caller that learns the operation as it runs.
            #[inline]
            pub fn entry<B: crate::IntrinsicBackend>(self) -> crate::EntryFn {
                let table: &'static [crate::EntryFn; #total] = const { &[#(#entry_points),*] };
                table[self as usize]
            }

            /// Returns the Scheme name of this operation.
            #[inline]
            pub fn name(self) -> &'static str {
                self.def().name
            }

            /// Returns the name of the runtime export that runs this operation: `gci_` and its Scheme name.
            pub const fn export(self) -> &'static str {
                match self {
                    #(#name::#variants => #exports,)*
                }
            }

            #(#wrappers)*
        }

        #(#directs)*

        /// Calls the macro `$then` with every operation, in the order of their numbers: its variant and the name of its export.
        #[macro_export]
        macro_rules! each_intrinsic {
            ($then:ident) => {
                $then! { #(#variants #exports;)* }
            };
        }
    })
}
