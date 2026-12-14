use std::collections::HashSet;

use proc_macro2::TokenStream;
use quote::{ToTokens, format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::punctuated::Punctuated;
use syn::{Data, DeriveInput, Error, Expr, Fields, Ident, LitInt, LitStr, Path, PathArguments, Token};

/// What `#[group(..)]` says of a group.
struct Declared {
    /// The path of `ragwort_vm_core`, or of a module that exports what the generated code names.
    core: TokenStream,
    name: LitStr,
    number: LitInt,
    /// The function that runs the value operations.
    calls: Option<Path>,
    /// The function that runs the reply operations.
    replies: Option<Path>,
    structs: Vec<Path>,
}

impl Parse for Declared {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut name = None;
        let mut number = None;
        let mut calls = None;
        let mut replies = None;
        let mut structs = Vec::new();
        let mut core = None;
        while !input.is_empty() {
            // `crate` is a keyword.
            let key = input.call(Ident::parse_any)?;
            if key == "structs" {
                let listed;
                syn::parenthesized!(listed in input);
                structs.extend(Punctuated::<Path, Token![,]>::parse_terminated(&listed)?);
            } else {
                input.parse::<Token![=]>()?;
                if key == "name" {
                    Self::once(&key, &mut name, input.parse()?)?;
                } else if key == "number" {
                    Self::once(&key, &mut number, input.parse()?)?;
                } else if key == "calls" {
                    Self::once(&key, &mut calls, input.parse()?)?;
                } else if key == "replies" {
                    Self::once(&key, &mut replies, input.parse()?)?;
                } else if key == "crate" {
                    Self::once(&key, &mut core, input.parse::<Path>()?)?;
                } else {
                    return Err(Error::new(key.span(), "a group has `name`, `number`, `calls`, `replies`, `structs(..)` and `crate`"));
                }
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        let Some(name) = name else {
            return Err(input.error("the group has no `name`"));
        };
        let Some(number) = number else {
            return Err(input.error("the group has no `number`"));
        };
        let core = match core {
            Some(path) => quote!(#path),
            None => quote!(::ragwort_vm_core),
        };
        Ok(Declared { core, name, number, calls, replies, structs })
    }
}

impl Declared {
    /// Stores `value` in `place`, which `key` names. Fails if the key is written twice.
    fn once<T>(key: &Ident, place: &mut Option<T>, value: T) -> syn::Result<()> {
        if place.is_some() {
            return Err(Error::new(key.span(), "written twice"));
        }
        *place = Some(value);
        Ok(())
    }

    /// Returns the declaration of the group of `item`.
    fn of(item: &DeriveInput) -> syn::Result<Declared> {
        let mut found = None;
        for attribute in &item.attrs {
            if attribute.path().is_ident("group") {
                if found.is_some() {
                    return Err(Error::new_spanned(attribute, "a group has one `#[group(..)]`"));
                }
                found = Some(attribute.parse_args::<Declared>()?);
            }
        }
        match found {
            Some(declared) => Ok(declared),
            None => Err(Error::new_spanned(&item.ident, "write `#[group(name = \"..\", number = .., calls = ..)]` on the group")),
        }
    }

    /// Returns the type of the view of the struct `built`, which `#[derive(BuiltinStruct)]` declares next to the struct. An
    /// `impl` cannot leave out the lifetime of the struct, and a struct without fields has none. The view always has one.
    fn view(built: &Path) -> syn::Result<TokenStream> {
        let mut view = built.clone();
        let Some(last) = view.segments.last_mut() else {
            return Err(Error::new_spanned(built, "a struct has a name"));
        };
        if !matches!(last.arguments, PathArguments::None) {
            return Err(Error::new_spanned(built, "write the name of the struct alone"));
        }
        last.ident = format_ident!("{}Ref", last.ident);
        Ok(quote!(#view<'static>))
    }

    /// Returns whether the group lists the struct `built`.
    fn lists(&self, built: &Path) -> bool {
        let wanted = built.to_token_stream().to_string();
        for listed in &self.structs {
            if listed.to_token_stream().to_string() == wanted {
                return true;
            }
        }
        false
    }
}

/// What `#[op(..)]` or `#[reply(..)]` says of an operation: `"name", arity`, then the flags, then `key = value` pairs.
struct Written {
    name: LitStr,
    arity: Expr,
    flags: Vec<Ident>,
    rule: Option<Path>,
    makes: Option<Ident>,
    builds: Option<Path>,
    returns: Option<Expr>,
    needs_all: Option<Expr>,
    needs_first: Option<Expr>,
    test: Option<Expr>,
}

impl Parse for Written {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let name: LitStr = input.parse()?;
        input.parse::<Token![,]>()?;
        let arity: Expr = input.parse()?;
        let mut written = Written { name, arity, flags: Vec::new(), rule: None, makes: None, builds: None, returns: None, needs_all: None, needs_first: None, test: None };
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
                Declared::once(&key, &mut written.rule, input.parse()?)?;
            } else if key == "makes" {
                Declared::once(&key, &mut written.makes, input.parse()?)?;
            } else if key == "builds" {
                Declared::once(&key, &mut written.builds, input.parse()?)?;
            } else if key == "returns" {
                Declared::once(&key, &mut written.returns, input.parse()?)?;
            } else if key == "needs_all" {
                Declared::once(&key, &mut written.needs_all, input.parse()?)?;
            } else if key == "needs_first" {
                Declared::once(&key, &mut written.needs_first, input.parse()?)?;
            } else if key == "test" {
                Declared::once(&key, &mut written.test, input.parse()?)?;
            } else {
                return Err(Error::new(key.span(), "an operation has `rule`, `makes`, `builds`, `returns`, `needs_all`, `needs_first` and `test`"));
            }
        }
        if let (Some(_), Some(first)) = (&written.needs_all, &written.needs_first) {
            return Err(Error::new_spanned(first, "an operation has `needs_all` or `needs_first`, not both"));
        }
        Ok(written)
    }
}

/// An operation of a group: a variant with what is written on it.
struct Operation {
    variant: Ident,
    /// Whether the operation returns a reply and not a value.
    replies: bool,
    written: Written,
}

impl Operation {
    /// Returns the operation of `variant`.
    fn of(variant: &syn::Variant) -> syn::Result<Operation> {
        if !matches!(variant.fields, Fields::Unit) {
            return Err(Error::new_spanned(&variant.fields, "an operation has no fields"));
        }
        if let Some((_, value)) = &variant.discriminant {
            return Err(Error::new_spanned(value, "the number of an operation is its position"));
        }
        let mut found = None;
        for attribute in &variant.attrs {
            let replies = attribute.path().is_ident("reply");
            if !replies && !attribute.path().is_ident("op") {
                continue;
            }
            if found.is_some() {
                return Err(Error::new_spanned(attribute, "an operation has one `#[op(..)]` or `#[reply(..)]`"));
            }
            found = Some(Operation { variant: variant.ident.clone(), replies, written: attribute.parse_args::<Written>()? });
        }
        match found {
            Some(operation) => Ok(operation),
            None => Err(Error::new_spanned(&variant.ident, "write `#[op(\"name\", arity)]` or `#[reply(\"name\", arity)]` on the operation")),
        }
    }

    /// Returns the expression of the operation's entry in the table of the group `group`.
    fn entry(&self, group: &Ident, declared: &Declared) -> syn::Result<TokenStream> {
        let core = &declared.core;
        let Written { name, arity, flags, rule, makes, builds, returns, needs_all, needs_first, test } = &self.written;
        let variant = &self.variant;
        let traits = quote!(#core::Traits::from_bits_truncate(0 #(| #core::Traits::#flags.bits())*));
        let mut entry = if self.replies {
            if declared.replies.is_none() {
                return Err(Error::new_spanned(name, "the group has no `replies` function"));
            }
            // Only the result of a value operation is checked. See `built`.
            if let Some(built) = builds {
                return Err(Error::new_spanned(built, "only a value operation has `builds`"));
            }
            quote!(#core::IntrinsicOp::reply(#name, #arity, #traits, #group::reply_op::<{ #group::#variant as u16 }, { #arity }>))
        } else {
            if declared.calls.is_none() {
                return Err(Error::new_spanned(name, "the group has no `calls` function"));
            }
            quote! {
                #core::IntrinsicOp::value(#name, #arity, #traits, #core::ValueFns {
                    slice: #group::call_slice::<{ #group::#variant as u16 }, { #arity }>,
                    one: #group::call_one::<{ #group::#variant as u16 }, { #arity }>,
                    two: #group::call_two::<{ #group::#variant as u16 }, { #arity }>,
                    three: #group::call_three::<{ #group::#variant as u16 }, { #arity }>,
                })
            }
        };
        if let Some(rule) = rule {
            entry = quote!(#entry.with_rule(#rule));
        }
        if let Some(made) = makes {
            entry = quote!(#entry.with_kind(#core::kind::Kind::#made));
        }
        if let Some(built) = builds {
            if !declared.lists(built) {
                return Err(Error::new_spanned(built, "the group lists no such struct: name it in `structs(..)`"));
            }
            let view = Declared::view(built)?;
            entry = quote!(#entry.building(<#view as #core::structs::Grouped>::DECLARED));
        }
        if let Some(kinds) = returns {
            entry = quote!(#entry.with_returns(#kinds));
        }
        if let Some(kinds) = needs_all {
            entry = quote!(#entry.with_needs(#core::intrinsics::Needs::All(#kinds)));
        }
        if let Some(kinds) = needs_first {
            entry = quote!(#entry.with_needs(#core::intrinsics::Needs::First(#kinds)));
        }
        if let Some(test) = test {
            entry = quote!(#entry.with_test(#test));
        }
        Ok(entry)
    }
}

/// Returns the functions that the table of `group` names for its value operations. `calls` runs an operation. `makers` are
/// the value operations with `builds`, each with the view type of its struct.
fn value_wrappers(core: &TokenStream, group: &Ident, calls: &Path, makers: &[(&Ident, TokenStream)]) -> TokenStream {
    let fns = quote!(#core::intrinsics::ValueFns);
    // A group with no `builds` gets the plain calls, and no `built`.
    let mut checked = TokenStream::new();
    if !makers.is_empty() {
        let mut tests = Vec::new();
        for (variant, view) in makers {
            tests.push(quote! {
                if OP == #group::#variant as u16 {
                    return #fns::exact(mc, result, <#view as #core::structs::Grouped>::DECLARED);
                }
            });
        }
        checked = quote! {
            /// Refuses a result of operation `OP` that breaks its `builds`: the compiler relies on it. `OP` is a constant, so
            /// an operation without `builds` keeps no test.
            #[inline(always)]
            fn built<'gc, const OP: u16>(
                mc: &#core::gc::Mutation<'gc>,
                result: ::core::result::Result<#core::gc::Value<'gc>, #core::Fault>,
            ) -> ::core::result::Result<#core::gc::Value<'gc>, #core::Fault> {
                #(#tests)*
                result
            }
        };
    }
    let of = quote! {
        let Some(op) = #group::of(OP) else { return #fns::failed(fault, #core::Fault::Malformed) };
    };
    let context = quote!(&mut #core::HostContext { mc, fuel, task });
    let checks = !makers.is_empty();
    let args_called = checked_call(group, checks, quote!(#calls(op, #context, args)));
    let one_called = checked_call(group, checks, quote!(#calls(op, #context, [first])));
    let two_called = checked_call(group, checks, quote!(#calls(op, #context, [first, second])));
    let three_called = checked_call(group, checks, quote!(#calls(op, #context, [first, second, third])));
    let leading = quote! {
        mc: &#core::gc::Mutation<'gc>,
        fuel: &mut #core::Fuel,
        task: ::core::option::Option<#core::gc::Gc<'gc, #core::objects::Task>>,
        fault: &mut #core::Fault,
    };
    quote! {
        /// Runs the value operation `OP`, whose encoded arity is `ARITY`, on a slice of arguments.
        #[inline(never)]
        fn call_slice<'gc, const OP: u16, const ARITY: i64>(#leading args: &[#core::gc::Value<'gc>]) -> #core::gc::Value<'gc> {
            if !#fns::accepts(ARITY, args.len() as u64) {
                return #fns::failed(fault, #core::Fault::Arity);
            }
            if #fns::in_arrays(ARITY) {
                return match *args {
                    [first] => #group::call_one::<OP, ARITY>(mc, fuel, task, fault, first),
                    [first, second] => #group::call_two::<OP, ARITY>(mc, fuel, task, fault, first, second),
                    [first, second, third] => #group::call_three::<OP, ARITY>(mc, fuel, task, fault, first, second, third),
                    _ => #fns::failed(fault, #core::Fault::Arity),
                };
            }
            #of
            #fns::returned(#args_called, fault)
        }

        /// Runs the value operation `OP` on one argument.
        #[inline(never)]
        fn call_one<'gc, const OP: u16, const ARITY: i64>(#leading first: #core::gc::Value<'gc>) -> #core::gc::Value<'gc> {
            if !#fns::accepts(ARITY, 1) {
                return #fns::failed(fault, #core::Fault::Arity);
            }
            #of
            #fns::returned(#one_called, fault)
        }

        /// Runs the value operation `OP` on two arguments.
        #[inline(never)]
        fn call_two<'gc, const OP: u16, const ARITY: i64>(#leading first: #core::gc::Value<'gc>, second: #core::gc::Value<'gc>) -> #core::gc::Value<'gc> {
            if !#fns::accepts(ARITY, 2) {
                return #fns::failed(fault, #core::Fault::Arity);
            }
            #of
            #fns::returned(#two_called, fault)
        }

        /// Runs the value operation `OP` on three arguments.
        #[inline(never)]
        fn call_three<'gc, const OP: u16, const ARITY: i64>(
            #leading
            first: #core::gc::Value<'gc>,
            second: #core::gc::Value<'gc>,
            third: #core::gc::Value<'gc>,
        ) -> #core::gc::Value<'gc> {
            if !#fns::accepts(ARITY, 3) {
                return #fns::failed(fault, #core::Fault::Arity);
            }
            #of
            #fns::returned(#three_called, fault)
        }

        #checked
    }
}

/// Returns the expression of the result of `call`, an operation of `group`, checked by `built` if `checks`.
fn checked_call(group: &Ident, checks: bool, call: TokenStream) -> TokenStream {
    if checks {
        quote!(#group::built::<OP>(mc, #call))
    } else {
        call
    }
}

/// Returns the function that the table of `group` names for its reply operations. `replies` runs an operation.
fn reply_wrapper(core: &TokenStream, group: &Ident, replies: &Path) -> TokenStream {
    quote! {
        /// Runs the reply operation `OP`, whose encoded arity is `ARITY`.
        fn reply_op<'s, 'gc, const OP: u16, const ARITY: i64>(
            cx: &mut #core::HostContext<'s, 'gc>,
            args: #core::HostArgs<'s, 'gc>,
        ) -> ::core::result::Result<#core::Reply<'gc>, #core::Fault> {
            let Some(op) = #group::of(OP) else { return ::core::result::Result::Err(#core::Fault::Malformed) };
            if !#core::intrinsics::ValueFns::accepts(ARITY, args.len() as u64) {
                return ::core::result::Result::Err(#core::Fault::Arity);
            }
            #replies(op, cx, args)
        }
    }
}

/// Returns the implementations of the traits that every group has: `Clone`, `Copy`, `Debug`, `PartialEq`, `Eq` and `Hash`.
fn standard_traits(group: &Ident, variants: &[&Ident]) -> TokenStream {
    let mut texts = Vec::new();
    for variant in variants {
        texts.push(variant.to_string());
    }
    quote! {
        impl ::core::clone::Clone for #group {
            #[inline]
            fn clone(&self) -> Self {
                *self
            }
        }

        impl ::core::marker::Copy for #group {}

        impl ::core::cmp::PartialEq for #group {
            #[inline]
            fn eq(&self, other: &Self) -> bool {
                *self as u16 == *other as u16
            }
        }

        impl ::core::cmp::Eq for #group {}

        impl ::core::hash::Hash for #group {
            #[inline]
            fn hash<H: ::core::hash::Hasher>(&self, state: &mut H) {
                state.write_u16(*self as u16);
            }
        }

        impl ::core::fmt::Debug for #group {
            fn fmt(&self, formatter: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                formatter.write_str(match *self {
                    #(#group::#variants => #texts,)*
                })
            }
        }
    }
}

pub(crate) fn expand(input: TokenStream) -> Result<TokenStream, Error> {
    let item: DeriveInput = syn::parse2(input)?;
    let Data::Enum(data) = &item.data else {
        return Err(Error::new_spanned(&item.ident, "a group is an enum, with a variant for each operation"));
    };
    if !item.generics.params.is_empty() {
        return Err(Error::new_spanned(&item.generics, "a group can't be generic"));
    }
    // Rust has no cast of an enum without variants, which the generated code uses.
    if data.variants.is_empty() {
        return Err(Error::new_spanned(&item.ident, "a group has at least one operation"));
    }
    if data.variants.len() > usize::from(u16::MAX) {
        return Err(Error::new_spanned(&item.ident, "more operations than a `u16` counts"));
    }
    let declared = Declared::of(&item)?;
    let core = &declared.core;
    let group = &item.ident;
    let mut names = HashSet::new();
    let mut variants = Vec::new();
    let mut entries = Vec::new();
    let mut operations = Vec::new();
    for variant in &data.variants {
        operations.push(Operation::of(variant)?);
    }
    for operation in &operations {
        if !names.insert(operation.written.name.value()) {
            return Err(Error::new_spanned(&operation.written.name, "two operations have this name"));
        }
        variants.push(&operation.variant);
        entries.push(operation.entry(group, &declared)?);
    }
    let mut makers = Vec::new();
    for operation in &operations {
        if let Some(built) = &operation.written.builds
            && !operation.replies
        {
            makers.push((&operation.variant, Declared::view(built)?));
        }
    }
    let mut wrappers = TokenStream::new();
    if let Some(calls) = &declared.calls {
        wrappers.extend(value_wrappers(core, group, calls, &makers));
    }
    if let Some(replies) = &declared.replies {
        wrappers.extend(reply_wrapper(core, group, replies));
    }
    if declared.calls.is_none() && declared.replies.is_none() {
        return Err(Error::new_spanned(group, "the group has no `calls` and no `replies` function"));
    }
    // The id of a struct holds the number of the group and the position in this list.
    let mut listed = HashSet::new();
    let mut declarations = Vec::new();
    let mut links = Vec::new();
    for (position, built) in declared.structs.iter().enumerate() {
        if !listed.insert(built.to_token_stream().to_string()) {
            return Err(Error::new_spanned(built, "the group lists this struct twice"));
        }
        let Ok(place) = u16::try_from(position) else {
            return Err(Error::new_spanned(built, "more structs than a `u16` counts"));
        };
        let view = Declared::view(built)?;
        let shape = quote!(<#built as #core::structs::Declaration>);
        declarations.push(quote! {
            #core::structs::BuiltinStruct::new(<#group as #core::Group>::NUMBER, #place, #shape::NAME, #shape::FIELDS, #shape::FLAGS)
                .constructed_by(#shape::CONSTRUCTOR)
        });
        // The compiler trusts that the constructor returns instances of the struct, as it trusts `builds`.
        let mut makers = Vec::new();
        let wanted = built.to_token_stream().to_string();
        for operation in &operations {
            let Some(made) = &operation.written.builds else { continue };
            if !operation.replies && made.to_token_stream().to_string() == wanted {
                makers.push(&operation.variant);
            }
        }
        links.push(quote! {
            const _: () = {
                if let ::core::option::Option::Some(constructor) = #shape::CONSTRUCTOR {
                    assert!(
                        false #(|| constructor.op() == #group::#makers as u16)*,
                        "the constructor of a struct is a value operation of its group with `builds` of the struct"
                    );
                }
            };
        });
        links.push(quote! {
            impl #core::structs::Grouped for #view {
                const DECLARED: &'static #core::structs::BuiltinStruct = &#group::STRUCTS[#position];
            }
        });
    }
    let name = &declared.name;
    let number = &declared.number;
    let standard = standard_traits(group, &variants);
    Ok(quote! {
        #standard

        impl #group {
            /// All operations in declaration order.
            pub const ALL: &'static [#group] = &[#(#group::#variants),*];

            /// The declarations of the group's structs, in the order of `structs(..)`.
            pub const STRUCTS: &'static [#core::structs::BuiltinStruct] = &[#(#declarations),*];

            /// Returns the operation with the index `op`.
            pub const fn of(op: u16) -> ::core::option::Option<#group> {
                if (op as usize) < Self::ALL.len() {
                    ::core::option::Option::Some(Self::ALL[op as usize])
                } else {
                    ::core::option::Option::None
                }
            }

            /// Returns the index of this operation.
            pub const fn op(self) -> u16 {
                self as u16
            }

            /// Returns the `IntrinsicOp` of this operation.
            pub fn def(self) -> &'static #core::IntrinsicOp {
                &<#group as #core::Group>::TABLE.ops[self as usize]
            }

            /// Returns the Scheme name of this operation.
            pub fn name(self) -> &'static str {
                self.def().name
            }

            /// Runs this operation on `args` outside the loop of the VM. See `IntrinsicRef::run`.
            pub fn run<'gc>(
                self,
                mc: &#core::gc::Mutation<'gc>,
                args: &[#core::gc::Value<'gc>],
                fuel: &mut #core::Fuel,
            ) -> ::core::result::Result<#core::gc::Value<'gc>, #core::Fault> {
                self.def().run_outside(mc, args, fuel)
            }

            #wrappers
        }

        #(#links)*

        impl #core::Group for #group {
            const NUMBER: u16 = #number;

            // A `static` holds the table, so that the functions it names are compiled once, in the crate of the group.
            const TABLE: &'static #core::IntrinsicTable = {
                static TABLE: #core::IntrinsicTable = #core::IntrinsicTable {
                    name: #name,
                    ops: &[#(#entries),*],
                    structs: #group::STRUCTS,
                };
                &TABLE
            };
        }
    })
}
