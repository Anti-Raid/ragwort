//! Loads a module from its Scheme files.
//!
//! Every form is read and declared first. Then the forms are lowered in source order. A form that reads none of the module's
//! variables compiles at once. The others wait until every form is lowered: the module's assignments are
//! all known then, so calls of its procedures that no form assigns are inlined without a guard, or go straight to the callee's code. They compile by strongly connected
//! components of their reads, callees first, so a procedure's template exists before its callers compile, wherever it is defined.
//! The forms still run in source order.
//!
//! Without [`Source::inline_own`], no form waits for its callees: each compiles once it is lowered, and only a form that reads a
//! frozen table waits, so that its reads can be folded.

use ragwort_common_core::PrinterDef;
use ragwort_common_core::objects::Module;
use ragwort_compiler::front::module::{self, GRAPH_WORK, Loaded, Resolver};
use ragwort_compiler::Compiler;
use ragwort_compiler::front::{Callable, CompileError};
use ragwort_common_types::gc::{Gc, Mutation, OutOfMemory, Value};
use ragwort_common_types::symbol::Symbols;
use ragwort_common_types::syntax::SyntaxSession;
use ragwort_reader_scheme::Reading;

use crate::{Error, Expander, Top};

/// What [`load_with`] builds a module from.
///
/// - `name`: the module's name.
/// - `callable`: the host calls that its code can make by name.
/// - `printer`: writes the values in its interpolated strings, such as `ragwort_printer_scheme::printer`. With `None`, every
///   interpolated value must be a string.
/// - `files`: its files, in order. They form one body.
/// - `implicit`: modules that it requires implicitly, in order, which must have run. An export of a later module shadows the
///   same name from an earlier one. The module's own definitions and requires shadow all of them.
/// - `inline_own`: whether the back end inlines calls of the module's own procedures. If not, a form gains nothing from waiting
///   for its callees, so the forms compile in source order.
/// - `no_unsafe`: whether each `(rg/unsafe fast safe)` compiles as `safe`.
pub struct Source<'a, 'gc> {
    pub name: &'a str,
    pub callable: Callable,
    pub printer: Option<&'static PrinterDef>,
    pub files: &'a [&'a SyntaxSession],
    pub implicit: &'a [Gc<'gc, Module>],
    pub inline_own: bool,
    pub no_unsafe: bool,
}

/// A [`load_with`] error, with the index in [`Source::files`] of the file where it occurred. `file` is `None` for an error of
/// the whole module, such as one of its exports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Located {
    pub error: Error,
    pub file: Option<usize>,
}

/// Builds the module that `source` describes, and expands and compiles each of its forms with `compiler`, which also runs the code
/// of the module that runs during expansion. Names are interned in `symbols`. `resolver` finds the modules that `require` forms
/// name. The thunks of the result run the forms in source order.
pub fn load_with<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    compiler: &Compiler<'_>,
) -> Result<Loaded<'gc>, Located> {
    let mut load = Load { file: None };
    load.run(mc, symbols, source, resolver, compiler).map_err(|error| Located { error, file: load.file })
}

/// Expands the module that `source` describes, and returns it as data, as `docs/EXPANDED-MODULES.md` describes. It compiles and runs none of the module's forms, only the code that runs during
/// expansion. The arguments are those of [`load_with`].
pub fn expand_with<'gc>(
    mc: &Mutation<'gc>,
    symbols: Symbols<'gc>,
    source: &Source<'_, 'gc>,
    resolver: &mut dyn Resolver<'gc>,
    compiler: &Compiler<'_>,
) -> Result<Value<'gc>, Located> {
    let mut load = Load { file: None };
    load.expand(mc, symbols, source, resolver, compiler).map_err(|error| Located { error, file: load.file })
}

/// The state of one [`load_with`] or [`expand_with`].
struct Load {
    /// The index of the file whose form is being read, lowered or compiled.
    file: Option<usize>,
}

impl Load {
    fn expand<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        source: &Source<'_, 'gc>,
        resolver: &mut dyn Resolver<'gc>,
        compiler: &Compiler<'_>,
    ) -> Result<Value<'gc>, Error> {
        let (mut expander, tops) = self.declare(mc, symbols, source, resolver, compiler, true)?;
        let mut forms = Vec::with_capacity(tops.len());
        for (position, (file_index, top)) in tops.into_iter().enumerate() {
            self.file = Some(file_index);
            let defines_types = top.defines_types();
            forms.push((expander.lower(top, u32::try_from(position).map_err(|_| OutOfMemory)?)?, defines_types));
        }
        self.file = None;
        expander.data(&forms)
    }

    /// Reads and declares every form of `source`, and starts the module. Returns the forms that are left to lower, each with the index of its file. With `properties`, the core forms are
    /// for [`Expander::data`] and not for the compiler.
    fn declare<'a, 'gc>(
        &mut self,
        mc: &'a Mutation<'gc>,
        symbols: Symbols<'gc>,
        source: &Source<'_, 'gc>,
        resolver: &'a mut dyn Resolver<'gc>,
        compiler: &'a Compiler<'a>,
        properties: bool,
    ) -> Result<(Expander<'a, 'gc>, Vec<(usize, Top<'gc>)>), Error> {
        if let Some(name) = source.callable.clash() {
            return Err(Error::Compile(CompileError::HostName(name)));
        }
        let mut expander = Expander::new(mc, symbols, source.name, source.printer, source.implicit, resolver, compiler)?;
        expander.builder().set_callable(source.callable);
        expander.engine.no_unsafe = source.no_unsafe;
        if properties {
            expander.keep_properties();
        }
        let mut tops: Vec<(usize, Top)> = Vec::new();
        let mut declared = Vec::new();
        for (file_index, session) in source.files.iter().enumerate() {
            self.file = Some(file_index);
            let mut reading = Reading::new(mc, symbols, session)?;
            while let Some(node) = reading.read(&mut expander.tree)? {
                let first = u32::try_from(tops.len()).map_err(|_| OutOfMemory)?;
                expander.declare(node, first, &mut declared)?;
                for top in declared.drain(..) {
                    tops.push((file_index, top));
                }
            }
        }
        self.file = None;
        expander.provide()?;
        expander.skip_unnamed_templates();
        expander.builder().start(mc)?;
        Ok((expander, tops))
    }

    fn run<'gc>(
        &mut self,
        mc: &Mutation<'gc>,
        symbols: Symbols<'gc>,
        source: &Source<'_, 'gc>,
        resolver: &mut dyn Resolver<'gc>,
        compiler: &Compiler<'_>,
    ) -> Result<Loaded<'gc>, Error> {
        let (mut expander, tops) = self.declare(mc, symbols, source, resolver, compiler, false)?;
        let mut order = Order::new(tops.len());
        for (position, (file_index, top)) in tops.into_iter().enumerate() {
            self.file = Some(file_index);
            let index = u32::try_from(position).map_err(|_| OutOfMemory)?;
            let form = expander.lower(top, index)?;
            if !source.inline_own {
                if expander.builder().reads_frozen_table(mc, form.core())? {
                    order.held.push(Held { index, form, file: file_index, reads: Vec::new() });
                } else {
                    order.compiled[position] = Some(expander.builder().compile(mc, index, form)?);
                }
                continue;
            }
            let mut reads = Vec::new();
            let reads_own = expander.builder().forms_read(mc, index, form.core(), &mut reads)?;
            if reads.is_empty() && !reads_own {
                order.compiled[position] = Some(expander.builder().compile(mc, index, form)?);
            } else {
                order.held.push(Held { index, form, file: file_index, reads });
            }
        }
        order.finish(mc, &mut expander, self)?;
        let thunks: Vec<Value<'gc>> = order.compiled.into_iter().flatten().collect();
        self.file = None;
        let warnings = expander.take_warnings();
        let module = expander.finish()?;
        Ok(Loaded { module, thunks, warnings })
    }
}

/// A form that is lowered but not compiled.
struct Held<'gc> {
    index: u32,
    form: module::Form<'gc>,
    /// The index of its file.
    file: usize,
    /// The other forms that define the module variables it reads.
    reads: Vec<u32>,
}

/// The order in which a load compiles its forms.
struct Order<'gc> {
    /// The thunk of each compiled form, by index.
    compiled: Vec<Option<Value<'gc>>>,
    /// The forms that wait until every form is lowered, in source order.
    held: Vec<Held<'gc>>,
}

impl<'gc> Order<'gc> {
    fn new(count: usize) -> Self {
        Order { compiled: vec![None; count], held: Vec::new() }
    }

    /// Compiles the held forms once every form is lowered. The module is settled first, with every assignment known. Then the forms
    /// compile by strongly connected components of their reads, callees first, and in source order within a component.
    fn finish(&mut self, mc: &Mutation<'gc>, expander: &mut Expander<'_, 'gc>, load: &mut Load) -> Result<(), Error> {
        load.file = None;
        expander.builder().settle();
        let components = self.components(mc)?;
        let mut held: Vec<Option<Held<'gc>>> = std::mem::take(&mut self.held).into_iter().map(Some).collect();
        for component in components {
            for position in component {
                let Some(form) = held[position].take() else { continue };
                load.file = Some(form.file);
                self.compiled[form.index as usize] = Some(expander.builder().compile(mc, form.index, form.form)?);
            }
        }
        Ok(())
    }

    /// Returns the strongly connected components of the reads between the held forms, as positions in `held`: callees first, each
    /// in source order. Charges [`GRAPH_WORK`] for each form and each read.
    fn components(&self, mc: &Mutation<'gc>) -> Result<Vec<Vec<usize>>, Error> {
        let mut position_of = vec![usize::MAX; self.compiled.len()];
        for (position, held) in self.held.iter().enumerate() {
            position_of[held.index as usize] = position;
        }
        let mut edges = Vec::with_capacity(self.held.len());
        for held in &self.held {
            mc.spend_work(GRAPH_WORK).map_err(CompileError::from)?;
            let mut successors = Vec::new();
            for &read in &held.reads {
                mc.spend_work(GRAPH_WORK).map_err(CompileError::from)?;
                // A read of a compiled form, or of an index past the last form, adds no edge.
                if let Some(&position) = position_of.get(read as usize)
                    && position != usize::MAX
                {
                    successors.push(position);
                }
            }
            edges.push(successors);
        }
        let mut tarjan = Tarjan::new(&edges);
        for root in 0..edges.len() {
            if tarjan.indices[root].is_none() {
                tarjan.visit(root);
            }
        }
        let mut components = tarjan.components;
        for component in &mut components {
            component.sort_unstable();
        }
        Ok(components)
    }
}

/// Tarjan's algorithm, without recursion, over a graph of `edges` from each node to the nodes it reads.
struct Tarjan<'a> {
    edges: &'a [Vec<usize>],
    next: u32,
    indices: Vec<Option<u32>>,
    lowlink: Vec<u32>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    /// The components found so far. A component comes after every component that it reads.
    components: Vec<Vec<usize>>,
}

impl<'a> Tarjan<'a> {
    fn new(edges: &'a [Vec<usize>]) -> Self {
        let count = edges.len();
        Tarjan {
            edges,
            next: 0,
            indices: vec![None; count],
            lowlink: vec![0; count],
            on_stack: vec![false; count],
            stack: Vec::with_capacity(count),
            components: Vec::new(),
        }
    }

    /// Finds the components of the nodes that `root` reaches, with an explicit stack in place of recursion.
    fn visit(&mut self, root: usize) {
        let mut calls = vec![(root, 0)];
        self.enter(root);
        while let Some(&mut (node, ref mut next)) = calls.last_mut() {
            if let Some(&successor) = self.edges[node].get(*next) {
                *next += 1;
                match self.indices[successor] {
                    Some(index) if self.on_stack[successor] => self.lowlink[node] = self.lowlink[node].min(index),
                    Some(_) => {}
                    None => {
                        self.enter(successor);
                        calls.push((successor, 0));
                    }
                }
                continue;
            }
            calls.pop();
            if let Some(&(parent, _)) = calls.last() {
                self.lowlink[parent] = self.lowlink[parent].min(self.lowlink[node]);
            }
            if Some(self.lowlink[node]) == self.indices[node] {
                let mut component = Vec::new();
                while let Some(member) = self.stack.pop() {
                    self.on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                self.components.push(component);
            }
        }
    }

    fn enter(&mut self, node: usize) {
        self.indices[node] = Some(self.next);
        self.lowlink[node] = self.next;
        self.next += 1;
        self.stack.push(node);
        self.on_stack[node] = true;
    }
}
