//! The forms of a definition file, before anything is checked. `docs/DEFINITION-FILES.md` has the grammar.

use crate::sexpr::{SExpr, SExprKind};
use crate::term::{Problem, Span};

/// `(name [a ...] [x T] ... h) -> T body`
#[derive(Clone, Debug)]
pub struct Header {
    pub name: String,
    pub type_vars: Vec<String>,
    pub params: Vec<(String, SExpr)>,
    /// The names of the proofs that the definition gets after its parameters. Only a `narrow:` has one, and the definitions of an enum have several.
    pub proofs: Vec<String>,
    pub result: SExpr,
    pub body: SExpr,
}

impl Header {
    /// Returns the two answers of a definition whose body is `(if x answer answer)` with its only parameter.
    ///
    /// A test can take the place of `x` there, since it is evaluated once in any case. That is not so for a body that reads a parameter twice or only sometimes.
    pub fn answers(&self) -> Option<(bool, bool)> {
        let [(param, _)] = self.params.as_slice() else { return None };
        let Some(("if", [test, then, other])) = self.body.call() else { return None };
        match (test.symbol(), &then.kind, &other.kind) {
            (Some(name), SExprKind::Bool(then), SExprKind::Bool(other)) if name == param => Some((*then, *other)),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub name: String,
    pub fields: Vec<(String, SExpr)>,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
    Library(String),
    Enum { name: String, type_vars: Vec<String>, variants: Vec<Variant> },
    /// A type whose values only trusted procedures make and use. For each parameter, whether they can write such a part.
    /// `view` is set for a type whose values others can still change, so none may become an `Any`.
    Opaque { name: String, params: Vec<(String, bool)>, view: bool },
    /// A value of the parameter's type is one of the result type as it is. The body of the header means nothing.
    Subtype(Header),
    DefineType { name: String, params: Vec<(String, SExpr)>, ty: SExpr },
    Total(Header),
    Define(Header),
    Narrow { test: SExpr, result: bool, header: Header },
    Coerce(Header),
    /// From the position `any` on, the alternatives are for a first argument that is an `Any`.
    Overload { name: String, alternatives: Vec<String>, any: Option<usize>, fold: bool, chain: bool, otherwise: Option<String> },
    Primitive { name: String, ty: SExpr },
    PrimitiveEach { name: String, variable: String, types: Vec<SExpr>, ty: SExpr, fold: bool, otherwise: Option<String> },
    /// A test for values of one type. The result of the header is what a true answer says, and the body means nothing.
    TestOf(Header),
    Test { name: String, ty: SExpr },
    Kernel { name: String, operation: Vec<String> },
    PrimitiveType { name: String, kernel_name: String, literal: Option<String> },
    /// The constructors with the forms of their native values.
    /// Procedures that are only known as an `Any`.
    Untyped(Vec<String>),
    /// A type of the kernel that takes other types.
    KernelType { name: String, kernel_name: String },
    RuntimeForm { data: String, forms: Vec<(String, SExpr)>, join: Option<String> },
    /// A procedure that stands for an expression. It is checked in each place where it is used.
    Inline { name: String, params: Vec<String>, body: SExpr },
    /// With type variables, each value that needs a common type suggests what they are.
    CommonType { vars: Vec<String>, ty: SExpr },
    Special { name: String, form: String },
    Hint { from: SExpr, to: SExpr, text: String },
    Refuse { name: String, text: String },
    Danger { name: String, text: String },
    Message { key: String, text: String },
}

#[derive(Clone, Debug)]
pub struct Item {
    pub kind: ItemKind,
    pub span: Span,
}

impl ItemKind {
    /// Returns whether nothing checks that the form is right.
    pub fn is_trusted(&self) -> bool {
        matches!(self, Self::Primitive { .. } | Self::Subtype(_) | Self::PrimitiveEach { .. } | Self::Test { .. } | Self::TestOf(_) | Self::Kernel { .. } | Self::PrimitiveType { .. } | Self::KernelType { .. } | Self::Untyped(_) | Self::RuntimeForm { .. })
    }
}

impl Item {
    pub fn read_all(source: &str) -> Result<Vec<Self>, Problem> {
        let mut items = Vec::new();
        for form in SExpr::read_all(source)? {
            items.push(Self::read_one(&form)?);
        }
        Ok(items)
    }

    pub fn read_one(form: &SExpr) -> Result<Self, Problem> {
        Ok(Self { kind: Self::read(form)?, span: form.span })
    }

    fn read(form: &SExpr) -> Result<ItemKind, Problem> {
        let Some((head, rest)) = form.call() else {
            return Err(form.problem("expected a definition"));
        };
        let kind = match (head, rest) {
            ("library", [name]) => ItemKind::Library(name.name("a library")?),
            ("enum:", [target, variants @ ..]) if !variants.is_empty() => Self::read_enum(target, variants)?,
            ("opaque:", [target]) => Self::read_opaque(target, false)?,
            ("opaque:", [target, SExpr { kind: SExprKind::Keyword(keyword), .. }]) if keyword == "view" => Self::read_opaque(target, true)?,
            ("subtype:", [target, result]) => {
                let header = Header::read_target(target, result, result)?;
                if header.params.len() != 1 || !header.proofs.is_empty() {
                    return Err(target.problem("expected `(name [x Type])`"));
                }
                ItemKind::Subtype(header)
            }
            ("define-type", [target, ty]) => Self::read_define_type(target, ty)?,
            ("total:", rest) => ItemKind::Total(Header::read(form, rest)?),
            ("define:", rest) => ItemKind::Define(Header::read(form, rest)?),
            ("coerce:", rest) => ItemKind::Coerce(Header::read(form, rest)?),
            ("narrow:", [test, SExpr { kind: SExprKind::Bool(result), .. }, rest @ ..]) => {
                let header = Header::read(form, rest)?;
                if header.proofs.is_empty() {
                    return Err(form.problem("the last parameter of a `narrow:` is the proof"));
                }
                ItemKind::Narrow { test: test.clone(), result: *result, header }
            }
            ("overload:", [name, rest @ ..]) => {
                let (rest, otherwise) = Self::read_otherwise(rest)?;
                let (rest, fold, chain) = match rest {
                    [rest @ .., SExpr { kind: SExprKind::Keyword(keyword), .. }] if keyword == "fold" => (rest, true, false),
                    [rest @ .., SExpr { kind: SExprKind::Keyword(keyword), .. }] if keyword == "chain" => (rest, false, true),
                    _ => (rest, false, false),
                };
                let (mut alternatives, mut any) = (Vec::with_capacity(rest.len()), None);
                for alternative in rest {
                    if any.is_none() && matches!(&alternative.kind, SExprKind::Keyword(keyword) if keyword == "any") {
                        any = Some(alternatives.len());
                        continue;
                    }
                    alternatives.push(alternative.name("a name")?);
                }
                if alternatives.is_empty() {
                    return Err(form.problem("an `overload:` needs an alternative"));
                }
                ItemKind::Overload { name: name.name("a name")?, alternatives, any, fold, chain, otherwise }
            }
            ("primitive:", [name, ty]) => ItemKind::Primitive { name: name.name("a name")?, ty: ty.clone() },
            ("primitive-each:", [name, types, ty, rest @ ..]) => {
                let (rest, otherwise) = Self::read_otherwise(rest)?;
                let (rest, fold) = match rest {
                    [SExpr { kind: SExprKind::Keyword(keyword), .. }] if keyword == "fold" => (&[][..], true),
                    _ => (rest, false),
                };
                let ([variable, types @ ..], []) = (types.list("`[T Type ...]`")?, rest) else {
                    return Err(form.problem("expected `(primitive-each: name [T Type ...] type)`"));
                };
                ItemKind::PrimitiveEach { name: name.name("a name")?, variable: variable.name("a name")?, types: types.to_vec(), ty: ty.clone(), fold, otherwise }
            }
            ("test:", [target, ty]) => match target.call() {
                // `(name [a ...] [x From])`
                Some(_) => {
                    let header = Header::read_target(target, ty, ty)?;
                    if header.params.len() != 1 || !header.proofs.is_empty() {
                        return Err(target.problem("a `test:` has one parameter"));
                    }
                    ItemKind::TestOf(header)
                }
                None => ItemKind::Test { name: target.name("a name")?, ty: ty.clone() },
            },
            ("kernel:", [name, rest @ ..]) if !rest.is_empty() => {
                let mut operation = Vec::with_capacity(rest.len());
                for word in rest {
                    operation.push(word.name("an operation of the kernel")?);
                }
                ItemKind::Kernel { name: name.name("a name")?, operation }
            }
            ("primitive-type:", [name, kernel_name, rest @ ..]) => {
                let literal = match rest {
                    [] => None,
                    [SExpr { kind: SExprKind::Keyword(keyword), .. }, kind] if keyword == "literal" => Some(kind.name("a kind of literals")?),
                    _ => return Err(form.problem("expected `(primitive-type: Name kernel-name #:literal kind)`")),
                };
                ItemKind::PrimitiveType { name: name.name("a type name")?, kernel_name: kernel_name.name("a type of the kernel")?, literal }
            }
            ("untyped:", names) => {
                let mut untyped = Vec::with_capacity(names.len());
                for name in names {
                    untyped.push(name.name("a name")?);
                }
                ItemKind::Untyped(untyped)
            }
            ("kernel-type:", [name, kernel_name]) => ItemKind::KernelType { name: name.name("a type name")?, kernel_name: kernel_name.name("a type of the kernel")? },
            ("runtime-form:", [data, rest @ ..]) => {
                let (rest, join) = match rest {
                    [rest @ .., SExpr { kind: SExprKind::Keyword(keyword), .. }, join] if keyword == "join" => (rest, Some(join.name("a procedure")?)),
                    _ => (rest, None),
                };
                let mut forms = Vec::with_capacity(rest.len());
                for entry in rest {
                    let [constructor, value] = entry.list("`[Constructor value]`")? else {
                        return Err(entry.problem("expected `[Constructor value]`"));
                    };
                    forms.push((constructor.name("a constructor")?, value.clone()));
                }
                ItemKind::RuntimeForm { data: data.name("a type name")?, forms, join }
            }
            ("inline:", [target, body]) => {
                let Some((name, params)) = target.call() else {
                    return Err(target.problem("expected `(name x ...)`"));
                };
                let mut names = Vec::with_capacity(params.len());
                for param in params {
                    names.push(param.name("a parameter")?);
                }
                ItemKind::Inline { name: name.to_string(), params: names, body: body.clone() }
            }
            ("common-type:", [ty]) => ItemKind::CommonType { vars: Vec::new(), ty: ty.clone() },
            ("common-type:", [vars, ty]) => {
                let mut names = Vec::new();
                for var in vars.list("`[a ...]`")? {
                    names.push(var.name("a type variable")?);
                }
                ItemKind::CommonType { vars: names, ty: ty.clone() }
            }
            ("special:", [name, special]) => ItemKind::Special { name: name.name("a name")?, form: special.name("a form of the language")? },
            ("hint:", [from, to, text]) => ItemKind::Hint { from: from.clone(), to: to.clone(), text: Self::text(text)? },
            ("refuse:", [name, text]) => ItemKind::Refuse { name: name.name("a name")?, text: Self::text(text)? },
            ("danger:", [name, text]) => ItemKind::Danger { name: name.name("a name")?, text: Self::text(text)? },
            ("message:", [key, text]) => ItemKind::Message { key: key.name("the key of an error")?, text: Self::text(text)? },
            _ => return Err(form.problem(&format!("unknown or malformed definition `{head}`"))),
        };
        Ok(kind)
    }

    fn text(form: &SExpr) -> Result<String, Problem> {
        match &form.kind {
            SExprKind::String(text) => Ok(text.clone()),
            _ => Err(form.problem("expected a text")),
        }
    }

    /// Splits `#:else "text"` off the end.
    fn read_otherwise(forms: &[SExpr]) -> Result<(&[SExpr], Option<String>), Problem> {
        match forms {
            [rest @ .., SExpr { kind: SExprKind::Keyword(keyword), .. }, text] if keyword == "else" => Ok((rest, Some(Self::text(text)?))),
            _ => Ok((forms, None)),
        }
    }

    /// Reads `Name` or `(Name argument ...)`.
    fn target(form: &SExpr) -> Result<(String, &[SExpr]), Problem> {
        match form.call() {
            Some((name, rest)) => Ok((name.to_string(), rest)),
            None => Ok((form.name("a type name")?, &[])),
        }
    }

    fn read_enum(target: &SExpr, forms: &[SExpr]) -> Result<ItemKind, Problem> {
        let (name, vars) = Self::target(target)?;
        let mut type_vars = Vec::with_capacity(vars.len());
        for var in vars {
            type_vars.push(var.name("a type variable")?);
        }
        let mut variants = Vec::with_capacity(forms.len());
        for form in forms {
            let (name, fields) = Self::target(form)?;
            variants.push(Variant { name, fields: Header::read_params(fields)? });
        }
        Ok(ItemKind::Enum { name, type_vars, variants })
    }

    fn read_opaque(target: &SExpr, view: bool) -> Result<ItemKind, Problem> {
        let (name, vars) = Self::target(target)?;
        let mut params = Vec::with_capacity(vars.len());
        for var in vars {
            params.push(match var.items() {
                Some([var, SExpr { kind: SExprKind::Keyword(keyword), .. }]) if keyword == "mutable" => (var.name("a type variable")?, true),
                _ => (var.name("a type variable")?, false),
            });
        }
        Ok(ItemKind::Opaque { name, params, view })
    }

    fn read_define_type(target: &SExpr, ty: &SExpr) -> Result<ItemKind, Problem> {
        let (name, params) = Self::target(target)?;
        Ok(ItemKind::DefineType { name, params: Header::read_params(params)?, ty: ty.clone() })
    }
}

impl Header {
    fn read(form: &SExpr, parts: &[SExpr]) -> Result<Self, Problem> {
        let [target, arrow, result, body] = parts else {
            return Err(form.problem("expected `(name [x Type] ...) -> Type body`"));
        };
        if target.call().is_none() || arrow.symbol() != Some("->") {
            return Err(form.problem("expected `(name [x Type] ...) -> Type body`"));
        }
        Self::read_target(target, result, body)
    }

    fn read_target(target: &SExpr, result: &SExpr, body: &SExpr) -> Result<Self, Problem> {
        let Some((name, mut params)) = target.call() else {
            return Err(target.problem("expected `(name [x Type] ...)`"));
        };
        let mut type_vars = Vec::new();
        if let Some((first, rest)) = params.split_first()
            && let Some(names) = Self::names(first)
        {
            type_vars = names;
            params = rest;
        }
        let mut proofs = Vec::new();
        if let Some((last, rest)) = params.split_last()
            && let Some(name) = last.symbol()
        {
            proofs.push(name.to_string());
            params = rest;
        }
        Ok(Self { name: name.to_string(), type_vars, params: Self::read_params(params)?, proofs, result: result.clone(), body: body.clone() })
    }

    /// Returns the type variables of `[a b]`. The name of a type starts with a capital letter, so `[x Int]` is a parameter.
    fn names(form: &SExpr) -> Option<Vec<String>> {
        if !form.is_square() {
            return None;
        }
        let mut names = Vec::new();
        for item in form.items()? {
            let name = item.symbol()?;
            if !name.starts_with(char::is_lowercase) {
                return None;
            }
            names.push(name.to_string());
        }
        Some(names)
    }

    fn read_params(forms: &[SExpr]) -> Result<Vec<(String, SExpr)>, Problem> {
        let mut params = Vec::with_capacity(forms.len());
        for form in forms {
            let Some([name, ty]) = form.items() else {
                return Err(form.problem("expected `[name Type]`"));
            };
            params.push((name.name("a name")?, ty.clone()));
        }
        Ok(params)
    }
}
