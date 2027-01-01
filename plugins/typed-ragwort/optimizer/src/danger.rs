//! The places where a program uses what a `danger:` of the definition files names, which can break its types.
//!
//! This looks at the expanded code of the whole module. Untyped code matters as much as typed code, since it can catch an error of typed code and take a typed vector out of it.
//!
//! `rg/unsafe` is about the memory of the runtime and not about types, so it means nothing here.
#![forbid(unsafe_code)]

use ragwort::host::expanded::{Expression, ExpressionId, Form, Module, Place};
use ragwort_typechk::Problem;
use ragwort_typechk::elab::Definitions;
use ragwort_typechk::term::Span;

use crate::translate::Translator;

/// What the code around an expression says about it.
#[derive(Clone, Copy)]
struct Around {
    span: Span,
    /// Whether it is typed code, where a dangerous operation has to be in `rg/danger`.
    typed: bool,
    /// Whether it is in `rg/danger`.
    allowed: bool,
}

/// The places of a module, in the order of the source.
#[derive(Default)]
pub(crate) struct Dangers {
    /// Those that are allowed. A reader of the program has to look at them.
    pub places: Vec<Problem>,
    /// The ones in typed code outside of `rg/danger`.
    pub mistakes: Vec<Problem>,
}

impl Dangers {
    pub fn find(module: &Module, file: &str, definitions: &Definitions) -> Self {
        let mut found = Self::default();
        for form in &module.forms {
            let (value, typed) = match *form {
                Form::Define(slot, value) => {
                    let variable = module.variables.get(slot.0 as usize);
                    (value, variable.is_some_and(|variable| variable.properties.iter().any(|property| property.key == "typed")))
                }
                Form::Expression(value) | Form::DefineTypes(value) => (value, false),
            };
            found.look(module, file, definitions, value, Around { span: Span::default(), typed, allowed: false });
        }
        found.places.sort_by_key(|place| place.span.start);
        found.mistakes.sort_by_key(|place| place.span.start);
        found
    }

    fn look(&mut self, module: &Module, file: &str, definitions: &Definitions, root: ExpressionId, around: Around) {
        let mut todo = vec![(root, around)];
        while let Some((id, mut around)) = todo.pop() {
            if let Some(Place { file: number, start, end }) = module.place(id)
                && module.files.get(number as usize).is_some_and(|name| name == file)
            {
                around.span = Span::new(start as usize, end as usize);
            }
            let expression = module.expression(id);
            match expression {
                Expression::Property(property, _) if property.key == "typed" => around.typed = true,
                Expression::Property(property, _) if property.key == "danger" => around.allowed = true,
                Expression::Primitive { name, .. } => self.operation(definitions, name, around),
                Expression::Import { module, name: Some(name), .. } if Translator::is_library(module) => self.operation(definitions, name, around),
                _ => {}
            }
            todo.extend(expression.parts().into_iter().map(|part| (part, around)));
        }
    }

    fn operation(&mut self, definitions: &Definitions, name: &str, around: Around) {
        let Some(reason) = definitions.danger(name) else { return };
        let message = format!("`{name}` {reason}");
        if around.typed && !around.allowed {
            self.mistakes.push(Problem { message: format!("{message}: write it in `rg/danger`"), span: around.span });
        } else {
            self.places.push(Problem { message, span: around.span });
        }
    }
}
