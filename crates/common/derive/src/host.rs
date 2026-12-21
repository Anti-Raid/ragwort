//! `#[host_call]` and `#[derive(HostLibrary)]`. See the docs of `ragwort_embedding_host::host` for the syntax and the generated code.

use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use syn::ext::IdentExt;
use syn::parse::{Parse, ParseStream};
use syn::{Data, DeriveInput, Error, Fields, FnArg, GenericArgument, GenericParam, Ident, ItemFn, LitStr, Path, PathArguments, ReturnType, Token, Type};

#[cfg(test)]
#[path = "tests/host.rs"]
mod tests;

/// The error for a first parameter `&mut T` whose `T` is no type parameter.
const CONCRETE_CONTEXT: &str = "host calls are generic over the context: take `cx: &mut C` with `C: HostCx<'gc>`";

/// What `#[host_call(..)]` says of a function.
struct CallOptions {
    name: LitStr,
    /// The names of the flags, such as `DISCARD`.
    flags: Vec<Ident>,
    /// The path of `ragwort::host`, or of a module that exports the same names.
    host: TokenStream,
}

impl Parse for CallOptions {
    fn parse(input: ParseStream) -> syn::Result<Self> {
        let mut name = None;
        let mut flags = Vec::new();
        let mut host = None;
        while !input.is_empty() {
            // `crate` is a keyword.
            let key = input.call(Ident::parse_any)?;
            input.parse::<Token![=]>()?;
            if key == "name" {
                if name.is_some() {
                    return Err(Error::new(key.span(), "written twice"));
                }
                name = Some(input.parse::<LitStr>()?);
            } else if key == "flags" {
                flags.push(input.parse::<Ident>()?);
                while input.peek(Token![|]) {
                    input.parse::<Token![|]>()?;
                    flags.push(input.parse::<Ident>()?);
                }
            } else if key == "crate" {
                if host.is_some() {
                    return Err(Error::new(key.span(), "written twice"));
                }
                host = Some(input.parse::<Path>()?);
            } else {
                return Err(Error::new(key.span(), "a host call has `name`, `flags` and `crate`"));
            }
            if !input.is_empty() {
                input.parse::<Token![,]>()?;
            }
        }
        let Some(name) = name else {
            return Err(input.error("the host call has no `name`"));
        };
        Ok(CallOptions { name, flags, host: host_path(host) })
    }
}

/// Returns the path that generated code names the host module by: `path`, or `ragwort::host`, the module of the embedder crate.
fn host_path(path: Option<Path>) -> TokenStream {
    match path {
        Some(path) => quote!(#path),
        None => quote!(::ragwort::host),
    }
}

/// Returns `UpperCamelCase` for the `snake_case` name `name`.
fn camel_case(name: &Ident) -> Ident {
    let mut camel = String::new();
    for word in name.unraw().to_string().split('_') {
        let mut characters = word.chars();
        if let Some(first) = characters.next() {
            camel.extend(first.to_uppercase());
            camel.push_str(characters.as_str());
        }
    }
    format_ident!("{}", camel, span = name.span())
}

/// Returns the name of the type parameter that `ty` is, if it is one of `generics`: `C` in `&mut C`.
fn context_of(ty: &Type, generics: &syn::Generics) -> Option<Ident> {
    let Type::Reference(reference) = ty else { return None };
    reference.mutability?;
    let Type::Path(path) = &*reference.elem else { return None };
    let ident = path.path.get_ident()?;
    for param in &generics.params {
        if let GenericParam::Type(declared) = param
            && declared.ident == *ident
        {
            return Some(ident.clone());
        }
    }
    None
}

/// Returns whether `ty` is `&mut T` for some `T`.
fn is_mut_reference(ty: &Type) -> bool {
    matches!(ty, Type::Reference(reference) if reference.mutability.is_some())
}

/// Returns the name of the associated type if `ty` is `C::Value`, `C::Handle` or a typed value such as `C::Table`, for the context
/// type `context`.
fn associated(ty: &Type, context: Option<&Ident>) -> Option<Ident> {
    let context = context?;
    let Type::Path(path) = ty else { return None };
    if path.qself.is_some() || path.path.segments.len() != 2 {
        return None;
    }
    let first = &path.path.segments[0];
    let second = &path.path.segments[1];
    if first.ident != *context || !first.arguments.is_none() || !second.arguments.is_none() {
        return None;
    }
    if second.ident == "Value" || second.ident == "Handle" || typed_kind(&second.ident).is_some() {
        Some(second.ident.clone())
    } else {
        None
    }
}

/// Returns the [`HostKind`] marker of the typed value `name`, such as `AsTable` for `Table`.
fn typed_kind(name: &Ident) -> Option<Ident> {
    for typed in ["Table", "Shape", "Symbol", "Vector", "Str"] {
        if name == typed {
            return Some(format_ident!("As{}", typed));
        }
    }
    None
}

/// Returns `T` if `ty` is `Result<T, ..>`.
fn ok_type(ty: &Type) -> Option<&Type> {
    let Type::Path(path) = ty else { return None };
    let last = path.path.segments.last()?;
    if last.ident != "Result" {
        return None;
    }
    let PathArguments::AngleBracketed(arguments) = &last.arguments else { return None };
    match arguments.args.first()? {
        GenericArgument::Type(ok) => Some(ok),
        _ => None,
    }
}

/// Returns whether `ty` is a path whose last segment is `Reply`.
fn is_reply(ty: &Type) -> bool {
    let Type::Path(path) = ty else { return false };
    path.path.segments.last().is_some_and(|last| last.ident == "Reply")
}

/// Returns whether `ty` is `()`.
fn is_unit(ty: &Type) -> bool {
    matches!(ty, Type::Tuple(tuple) if tuple.elems.is_empty())
}

pub(crate) fn expand_call(attribute: TokenStream, item: TokenStream) -> syn::Result<TokenStream> {
    let options: CallOptions = syn::parse2(attribute)?;
    let function: ItemFn = syn::parse2(item)?;
    let host = &options.host;
    let signature = &function.sig;
    let function_name = &signature.ident;
    let type_name = camel_case(function_name);
    let visibility = &function.vis;
    let name = &options.name;
    let mut inputs = signature.inputs.iter().peekable();
    // A first parameter `&mut C`, for a type parameter `C`, gets the context. A concrete context would tie the call to one back
    // end, so it is refused.
    let mut context = None;
    if let Some(FnArg::Typed(first)) = inputs.peek() {
        context = context_of(&first.ty, &signature.generics);
        if context.is_none() && is_mut_reference(&first.ty) {
            return Err(Error::new_spanned(&first.ty, CONCRETE_CONTEXT));
        }
    }
    let takes_context = context.is_some();
    if takes_context {
        inputs.next();
    }
    let context_type = context.clone().unwrap_or_else(|| format_ident!("__C"));
    let mut reads = Vec::new();
    let mut passed = Vec::new();
    if takes_context {
        passed.push(quote!(cx));
    }
    for (position, input) in inputs.enumerate() {
        let FnArg::Typed(typed) = input else {
            return Err(Error::new_spanned(input, "a host call is a free function"));
        };
        let read = format_ident!("arg{}", position);
        let ty = &typed.ty;
        let value = quote!(#host::arg(cx, #position)?);
        match associated(ty, context.as_ref()) {
            Some(name) if name == "Value" => reads.push(quote!(let #read = #value;)),
            Some(name) if name == "Handle" => reads.push(quote!(let #read = #host::HostCx::root(cx, #value)?;)),
            Some(name) => {
                let kind = typed_kind(&name);
                reads.push(quote!(let #read = #host::typed_arg::<_, #host::#kind>(cx, #value, #position)?;));
            }
            None => reads.push(quote!(let #read = <#ty as #host::FromArg<'__gc, #context_type>>::from_arg(cx, #value, #position)?;)),
        }
        passed.push(quote!(#read));
    }
    let arity = u32::try_from(passed.len() - usize::from(takes_context)).map_err(|_| Error::new_spanned(signature, "too many parameters"))?;
    let call = quote!(#function_name(#(#passed),*));
    let (called, returned) = match &signature.output {
        ReturnType::Default => (call, None),
        ReturnType::Type(_, ty) => match ok_type(ty) {
            Some(ok) => (quote!(#call?), Some(ok)),
            None => (call, Some(&**ty)),
        },
    };
    let returned_name = returned.and_then(|ty| associated(ty, context.as_ref()));
    let returned_kind = returned_name.as_ref().and_then(typed_kind);
    let reply = match (returned, returned_kind) {
        (None, _) => quote!({ #called; #host::Reply::Value(#host::HostCx::void(cx)) }),
        (Some(ty), _) if is_unit(ty) => quote!({ #called; #host::Reply::Value(#host::HostCx::void(cx)) }),
        (Some(ty), _) if is_reply(ty) => quote!(#called),
        (Some(_), _) if returned_name.as_ref().is_some_and(|name| name == "Value") => quote!(#host::Reply::Value(#called)),
        (Some(_), Some(kind)) => quote!({
            let result = #called;
            #host::Reply::Value(#host::typed_value::<_, #host::#kind>(cx, result))
        }),
        (Some(_), None) => quote!({
            let result = #called;
            #host::Reply::Value(#host::IntoValue::<'__gc, #context_type>::into_value(result, cx)?)
        }),
    };
    let mut flags = quote!(#host::HostFlags::empty());
    for flag in &options.flags {
        flags = quote!(#flags.union(#host::HostFlags::#flag));
    }
    let documentation = format!("The host call `{}` of [`{}`].", name.value(), function_name);
    Ok(quote! {
        #function

        #[doc = #documentation]
        #[derive(Clone, Copy, Debug)]
        #visibility struct #type_name;

        impl #host::HostCall for #type_name {
            const DEF: #host::HostDef = #host::HostDef { name: #name, arity: #host::ExpectedArity::Exactly(#arity), flags: #flags };

            #[inline]
            // A function that returns `Result<Reply, E>` is called as `Ok(function(..)?)`, which converts `E` to a fault.
            #[allow(clippy::needless_question_mark)]
            fn call<'__gc, #context_type: #host::HostCx<'__gc>>(cx: &mut #context_type) -> ::core::result::Result<#host::Reply<#context_type::Value>, #host::Fault> {
                #(#reads)*
                ::core::result::Result::Ok(#reply)
            }
        }
    })
}

pub(crate) fn expand_library(input: TokenStream) -> syn::Result<TokenStream> {
    let item: DeriveInput = syn::parse2(input)?;
    let Data::Enum(data) = &item.data else {
        return Err(Error::new_spanned(&item.ident, "a host library is an enum"));
    };
    let mut path = None;
    for attribute in &item.attrs {
        if attribute.path().is_ident("host_library") {
            attribute.parse_nested_meta(|meta| {
                if meta.path.is_ident("crate") {
                    path = Some(meta.value()?.parse::<Path>()?);
                    Ok(())
                } else {
                    Err(meta.error("a host library has `crate`"))
                }
            })?;
        }
    }
    let host = host_path(path);
    let mut calls = Vec::new();
    let mut variants = Vec::new();
    for variant in &data.variants {
        if !matches!(variant.fields, Fields::Unit) {
            return Err(Error::new_spanned(variant, "an entry of a host library has no fields"));
        }
        let mut call = None;
        for attribute in &variant.attrs {
            if attribute.path().is_ident("host") {
                call = Some(attribute.parse_args::<Path>()?);
            }
        }
        let ident = &variant.ident;
        variants.push(ident.clone());
        calls.push(call.unwrap_or_else(|| Path::from(ident.clone())));
    }
    if calls.len() > usize::from(u16::MAX) {
        return Err(Error::new_spanned(&item.ident, "too many host calls"));
    }
    let entries = (0..calls.len()).map(|entry| entry as u16);
    let name = &item.ident;
    let (impl_generics, type_generics, where_clause) = item.generics.split_for_impl();
    // The enum only names the entries, so nothing else makes its variants.
    let used = if item.generics.params.is_empty() && !variants.is_empty() {
        quote!(const _: () = { let _ = [#(#name::#variants),*]; };)
    } else {
        quote!()
    };
    Ok(quote! {
        #used

        impl #impl_generics #host::HostLibrary for #name #type_generics #where_clause {
            const DEFS: &'static [#host::HostDef] = &[#(<#calls as #host::HostCall>::DEF),*];

            #[inline]
            fn run<'__gc, __C: #host::HostCx<'__gc>>(entry: u16, cx: &mut __C) -> ::core::result::Result<#host::Reply<__C::Value>, #host::Fault> {
                match entry {
                    #(#entries => <#calls as #host::HostCall>::call(cx),)*
                    _ => ::core::result::Result::Err(#host::Fault::Malformed),
                }
            }
        }
    })
}
