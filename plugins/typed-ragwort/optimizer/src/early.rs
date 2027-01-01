//! Which variables code can read before they have their values.
//!
//! `define-values` first gives each variable `#<void>`, and the producer then runs. Code that reads a variable at that time sees a value of the wrong type.

use std::collections::{HashMap, HashSet};

use ragwort::host::expanded::{Expression, ExpressionId, LocalId, Module as Expanded, VariableSlot};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Name {
    Local(LocalId),
    Variable(VariableSlot),
}

/// What the code so far can have read or assigned. A procedure only counts once other code mentions it, since nothing can call it before.
pub struct Early<'m> {
    expanded: &'m Expanded,
    /// The procedures that nothing has mentioned yet.
    waiting: HashMap<Name, ExpressionId>,
    mentioned: HashSet<Name>,
}

impl<'m> Early<'m> {
    pub fn new(expanded: &'m Expanded) -> Self {
        Self { expanded, waiting: HashMap::new(), mentioned: HashSet::new() }
    }

    /// Notes the definition of a variable.
    pub fn define(&mut self, name: Name, value: ExpressionId) {
        let mut inner = value;
        while let Expression::Property(_, next) = self.expanded.expression(inner) {
            inner = *next;
        }
        let is_procedure = matches!(self.expanded.expression(inner), Expression::Lambda(_) | Expression::CaseLambda(_));
        if is_procedure && !self.mentioned.contains(&name) {
            self.waiting.insert(name, value);
        } else {
            self.run(value);
        }
    }

    /// Notes code that runs. Each part of the program is looked at once.
    pub fn run(&mut self, code: ExpressionId) {
        let mut todo = vec![code];
        while let Some(id) = todo.pop() {
            let expression = self.expanded.expression(id);
            todo.extend(expression.parts());
            let name = match expression {
                Expression::Local(local) | Expression::SetLocal(local, _) => Name::Local(*local),
                Expression::Variable(slot) | Expression::SetVariable(slot, _) => Name::Variable(*slot),
                _ => continue,
            };
            self.mentioned.insert(name);
            todo.extend(self.waiting.remove(&name));
        }
    }

    pub fn is_mentioned(&self, name: Name) -> bool {
        self.mentioned.contains(&name)
    }
}
