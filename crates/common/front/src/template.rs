//! Inline templates: the code of a procedure that the compiler can integrate at its calls.
//!
//! A template is a flat copy of the procedure's optimized code (see [`Inline`]). The compiler makes it once the procedure's form is
//! compiled, and integrates it at a call when the result is small enough. The front end only stores templates, in a module's
//! [`Interface`](crate::module::Interface) and its builder.
//!
//! A template refers to its constants through the constant pool of the procedure's own code (see [`Constant`]), so it can hold any
//! constant without holding a value of the heap. Its positions are lines of the file that defines the procedure (see [`Line`]):
//! - [`Recorder`] turns the sites of the code into lines when a template is made.
//! - [`Placer`] turns them back into sites when a template is integrated.

use ragwort_common_types::Wire;
use ragwort_common_types::gc::{Immediate, Mutation, Value};
use ragwort_common_types::string::{self, Strings, chars};
use ragwort_common_types::symbol::Symbol;
use ragwort_common_types::syntax::SyntaxSource;
use ragwort_common_core::Request;
use ragwort_common_intrinsics::Intrinsic;

use crate::hash::HashMap;
use crate::ir::Sites;
use crate::module::interned;
use crate::{CompileError, Position, Prim};

/// The most nodes that a template holds. A clause that does not fit gets no body.
pub const MAX_STORED: usize = 96;
/// The body of a clause too big to store. A call that runs the clause stays a call.
pub const NO_BODY: u32 = u32::MAX;
/// The most frames that one template records. A template with more loses the entries of its inlined calls.
const MAX_FRAMES: usize = 16;

/// A range of a template's list.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Wire)]
pub struct Range {
    pub start: u32,
    pub len: u32,
}

impl Range {
    pub fn indices(self) -> std::ops::Range<usize> {
        self.start as usize..self.start as usize + self.len as usize
    }

    /// Returns whether the range is within a list of `len` items.
    fn within(self, len: usize) -> bool {
        self.start as usize + self.len as usize <= len
    }
}

/// A constant of a template.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Constant {
    Immediate(Immediate),
    /// Entry `n` of [`Inline::pool`]: the index of the constant in the constant pool of the procedure's code.
    Pooled(u32),
}

/// A node of a template. Nodes refer to other nodes by index into [`Inline::nodes`], and to variables by local number: the
/// procedure's parameters and every variable that the code binds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum Stored {
    Quote(Constant),
    Ref(u32),
    /// A read of the defining module's variable `slot`, which no code assigns.
    Slot(u32),
    If(u32, u32, u32),
    /// An index, arms in [`Inline::ids`], and the default arm.
    Switch(u32, Range, u32),
    Seq(u32, u32),
    /// The local of the raised value, whether the guard is traced, the body and the handler.
    Guard(u32, bool, u32, u32),
    Outside(u32, u32),
    /// Bindings in [`Inline::binds`], and the body.
    Let(Range, u32),
    Set(u32, u32),
    /// A callee, and arguments in [`Inline::ids`].
    App(u32, Range),
    /// A function of [`Inline::functions`].
    Lambda(u32),
    Intrinsic(Prim, Range),
    ApplyIntrinsic(Prim, Range),
}

/// A binding of a [`Stored::Let`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub enum StoredBind {
    Val(u32, u32),
    /// A group of mutually recursive functions in [`Inline::groups`], as pairs of a local and a function.
    Fix(Range),
}

/// A function of a template: clauses in [`Inline::clauses`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct StoredFunction {
    pub clauses: Range,
    /// Whether the function is a branch join that cp0 made: the calls of a join stay calls when the template is integrated.
    pub join: bool,
}

/// A clause of a [`StoredFunction`]. Its parameters are locals in [`Inline::vars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Wire)]
pub struct StoredClause {
    pub optional: u32,
    pub params: Range,
    pub rest: Option<u32>,
    pub body: u32,
}

/// The source line of an operation in a template.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Wire)]
pub struct Line {
    /// 0 for the procedure's own code, or the index of an [`Inline::frames`] entry plus one.
    pub frame: u32,
    /// The line in the frame's file, or 0 if unknown.
    pub number: u32,
}

/// A call that was inlined into a procedure before its template was made. Each integration records the call again, so tracebacks
/// keep its entry.
#[derive(Clone, Debug, PartialEq, Eq, Wire)]
pub struct Frame {
    /// The name of the inlined procedure.
    pub name: Box<str>,
    /// The file that defines the inlined procedure.
    pub file: Box<str>,
    /// The line of the call. Its frame comes before this one.
    pub call: Line,
}

/// The template of a procedure: a flat copy of its code. Function 0 is the procedure itself. A call runs its first clause that takes
/// the call's number of arguments.
#[derive(Clone, Debug, Default, PartialEq, Eq, Wire)]
pub struct Inline {
    pub nodes: Box<[Stored]>,
    /// The lines of the nodes, as runs: an entry gives the line of its node and of the nodes after it, up to the next entry's. Nodes
    /// before the first entry have no line. Neighbouring nodes mostly share a line, so this is much shorter than a line per node.
    pub lines: Box<[(u32, Line)]>,
    pub ids: Box<[u32]>,
    pub binds: Box<[StoredBind]>,
    pub groups: Box<[(u32, u32)]>,
    pub vars: Box<[u32]>,
    pub functions: Box<[StoredFunction]>,
    pub clauses: Box<[StoredClause]>,
    /// The number of locals.
    pub locals: u32,
    /// The constants of [`Constant::Pooled`], as indices into the constant pool of the procedure's code.
    pub pool: Box<[u32]>,
    /// The calls that were inlined into the procedure before the template was made. A [`Line`] names one by its index plus one.
    pub frames: Box<[Frame]>,
    /// The file that defines the procedure and the line where its definition starts, if known.
    pub origin: Option<(Box<str>, u32)>,
    /// The variables of the defining module that the template reads. Each must be defined when a call is integrated.
    pub slots: Box<[u32]>,
    /// Whether the procedure is a thin wrapper of one operation. An integrated call of a wrapper records no inlined call, so an error
    /// in it is reported at the call.
    pub wrapper: bool,
}

/// An operand of a struct procedure's operation: a parameter, the module variable that holds the struct type, or a field index.
#[derive(Clone, Copy, Debug)]
pub enum Operand {
    Param(u32),
    Slot(u32),
    Index(u32),
}

impl Inline {
    /// Returns the template of a procedure of `params` parameters that does `intrinsic` with `operands`, such as a struct accessor.
    pub fn of_call(intrinsic: Intrinsic, params: u32, operands: &[Operand]) -> Self {
        // The operation is the body, node 0. Its operands follow it, as in every template.
        let count = operands.len() as u32;
        let mut nodes = Vec::with_capacity(operands.len() + 1);
        nodes.push(Stored::Intrinsic(Prim::Intrinsic(intrinsic), Range { start: 0, len: count }));
        let mut slots = Vec::new();
        for &operand in operands {
            nodes.push(match operand {
                Operand::Param(param) => Stored::Ref(param),
                Operand::Slot(slot) => {
                    slots.push(slot);
                    Stored::Slot(slot)
                }
                Operand::Index(index) => Stored::Quote(Constant::Immediate(Value::fixnum(i64::from(index)).and_then(Value::immediate).expect("an index is a fixnum"))),
            });
        }
        slots.sort_unstable();
        slots.dedup();
        Self {
            lines: Box::default(),
            ids: (1..=count).collect(),
            nodes: nodes.into(),
            vars: (0..params).collect(),
            functions: Box::new([StoredFunction { clauses: Range { start: 0, len: 1 }, join: false }]),
            clauses: Box::new([StoredClause { optional: 0, params: Range { start: 0, len: params }, rest: None, body: 0 }]),
            locals: params,
            slots: slots.into(),
            wrapper: true,
            ..Self::default()
        }
    }

    /// Returns the clause of the procedure that a call with `count` arguments runs, if the template holds its body.
    pub fn clause(&self, count: usize) -> Option<&StoredClause> {
        let function = self.functions.first()?;
        let clause = self.clauses.get(function.clauses.indices())?.iter().find(|clause| {
            let most = clause.params.len as usize;
            let least = most.saturating_sub(clause.optional as usize);
            count >= least && (clause.rest.is_some() || count <= most)
        })?;
        if clause.body == NO_BODY {
            None
        } else {
            Some(clause)
        }
    }

    /// Returns whether the template is well formed, so its expansion cannot fail or blow up. A template from a damaged image may not
    /// be. Checks that every index is in range, that each node and function has one parent, and that a node's children and the bodies
    /// of its functions come after it, so the code is a tree.
    pub fn is_valid(&self) -> bool {
        if self.functions.is_empty() {
            return false;
        }
        let mut next = 0;
        for &(start, _) in &self.lines {
            if start < next || start as usize >= self.nodes.len() {
                return false;
            }
            next = start + 1;
        }
        let mut check = Check { inline: self, seen: vec![false; self.nodes.len()], made: vec![false; self.functions.len()], functions: vec![(0, None)] };
        check.run()
    }

    /// Returns the line of node `node`. See [`Inline::lines`].
    pub fn line(&self, node: u32) -> Line {
        let runs = self.lines.partition_point(|&(start, _)| start <= node);
        match runs.checked_sub(1) {
            Some(run) => self.lines[run].1,
            None => Line::default(),
        }
    }

    /// Returns the runs of `lines`, a line per node, as [`Inline::lines`] keeps them.
    pub fn runs(lines: &[Line]) -> Box<[(u32, Line)]> {
        let mut runs: Vec<(u32, Line)> = Vec::new();
        for (node, &line) in lines.iter().enumerate() {
            let same = match runs.last() {
                Some(&(_, last)) => last == line,
                None => line == Line::default(),
            };
            if !same {
                runs.push((node as u32, line));
            }
        }
        runs.into()
    }

    /// Returns whether the procedure takes `count` arguments.
    pub fn takes(&self, count: usize) -> bool {
        self.clause(count).is_some()
    }

    pub fn slots(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots.iter().copied()
    }

    /// Returns whether the template is a thin wrapper. See [`Inline::wrapper`].
    pub fn is_wrapper(&self) -> bool {
        self.wrapper
    }

    /// Returns whether a template with `body` as its one clause's body is a thin wrapper: one operation of parameters, constants and
    /// module variables, or a `raise`. A template with frames is never one, because an integration of a wrapper records no inlined
    /// call and would lose them.
    pub fn wraps(&self, body: u32) -> bool {
        if !self.frames.is_empty() || self.clauses.len() != 1 {
            return false;
        }
        self.is_thin(body)
    }

    /// Returns whether the clause that a call with `count` arguments runs is a thin wrapper, as [`Inline::wraps`] says of a
    /// template's one clause. A clause of a `case-lambda` can be one, such as the clause of `+` for two arguments.
    pub fn wraps_call(&self, count: usize) -> bool {
        if !self.frames.is_empty() {
            return false;
        }
        match self.clause(count) {
            Some(clause) => self.is_thin(clause.body),
            None => false,
        }
    }

    /// Returns whether `body` is one operation of parameters, constants and module variables, or a `raise`.
    fn is_thin(&self, body: u32) -> bool {
        match self.nodes[body as usize] {
            Stored::Intrinsic(Prim::Request(Request::Raise), _) => true,
            Stored::Intrinsic(_, args) | Stored::ApplyIntrinsic(_, args) => {
                for &arg in &self.ids[args.indices()] {
                    if !matches!(self.nodes[arg as usize], Stored::Ref(_) | Stored::Quote(_) | Stored::Slot(_)) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }
}

/// Turns the sites of a procedure's code into the lines of its template.
pub struct Recorder<'x, 'gc> {
    mc: &'x Mutation<'gc>,
    sites: &'x Sites<'gc>,
    /// The source of the procedure's definition. Lines are lines of this file.
    source: Option<Value<'gc>>,
    /// Whether the code holds an inlined call with a traceback entry that the frames can't record.
    traced: bool,
    frames: Vec<Frame>,
    /// Maps the number of an inlined call in `sites` to its frame number.
    framed: HashMap<u32, u32>,
}

impl<'x, 'gc> Recorder<'x, 'gc> {
    /// Starts recording the lines of a procedure defined at `at`.
    pub fn new(mc: &'x Mutation<'gc>, sites: &'x Sites<'gc>, at: Option<Position<'gc>>) -> Self {
        Self { mc, sites, source: at.map(|at| at.source), traced: false, frames: Vec::new(), framed: HashMap::default() }
    }

    /// Returns the line of the code at `site`. Only an operation that can raise (`raises`) keeps the inlined call it is part of.
    pub fn line(&mut self, site: u32, raises: bool) -> Line {
        if !raises {
            return Line { frame: 0, number: self.known(site).unwrap_or(0) };
        }
        let found = self.sites.get(site).filter(|found| found.inlined != 0);
        let Some(found) = found else {
            return Line { frame: 0, number: self.known(site).unwrap_or(0) };
        };
        match self.frame(found.inlined, found.at) {
            Some(frame) => Line { frame, number: line_at(self.mc, found.at).unwrap_or(0) },
            None => {
                self.traced = true;
                Line::default()
            }
        }
    }

    /// Returns the frames, and whether the lines keep every traceback entry of the code.
    pub fn finish(self) -> (Box<[Frame]>, bool) {
        (self.frames.into(), !self.traced)
    }

    /// Returns the frame number of the inlined call `inlined`, which holds code at `inside`. Adds frames for the call and for the
    /// inlined calls around it. Returns `None` if a call has no known line or the template would have too many frames.
    fn frame(&mut self, inlined: u32, inside: Position<'gc>) -> Option<u32> {
        // The calls from `inlined` outward, each with a position inside it, up to a call with a frame or the procedure's own code.
        let mut chain = Vec::new();
        let (mut outer, mut at, mut parent) = (inlined, inside, 0);
        while outer != 0 {
            if let Some(&frame) = self.framed.get(&outer) {
                parent = frame;
                break;
            }
            if self.frames.len() + chain.len() >= MAX_FRAMES {
                return None;
            }
            let record = *self.sites.inlined.get((outer as usize).checked_sub(1)?)?;
            let call = self.sites.get(record.call)?;
            chain.push((outer, record, at, call));
            (outer, at) = (call.inlined, call.at);
        }
        for (number, record, at, call) in chain.into_iter().rev() {
            let line = if parent == 0 {
                self.known(record.call)?
            } else {
                line_at(self.mc, call.at)?
            };
            let name = name_of(self.mc, Symbol::of(record.name)?);
            let file = file_at(self.mc, at)?;
            self.frames.push(Frame { name, file, call: Line { frame: parent, number: line } });
            parent = self.frames.len() as u32;
            self.framed.insert(number, parent);
        }
        Some(parent)
    }

    /// Returns the line of `site` if it is code of the procedure itself, in its own file.
    fn known(&self, site: u32) -> Option<u32> {
        let site = self.sites.get(site).filter(|site| site.inlined == 0 && Some(site.at.source) == self.source)?;
        Some(SyntaxSource::of(site.at.source)?.location(self.mc, site.at.offset)?.line)
    }
}

/// Returns the file and line where `at` starts, the position of a procedure's definition.
pub fn origin_of<'gc>(mc: &Mutation<'gc>, at: Option<Position<'gc>>) -> Option<(Box<str>, u32)> {
    let at = at?;
    let source = SyntaxSource::of(at.source)?;
    let name = String::from_utf8_lossy(source.name(mc)?.bytes(mc)).into_owned();
    Some((name.into_boxed_str(), source.location(mc, at.offset)?.line))
}

/// Returns the line of `at`. A position whose source is a string holds a line number in `offset`.
fn line_at<'gc>(mc: &Mutation<'gc>, at: Position<'gc>) -> Option<u32> {
    if Strings::new(mc).string(at.source).is_some() {
        return Some(at.offset).filter(|&line| line != 0);
    }
    Some(SyntaxSource::of(at.source)?.location(mc, at.offset)?.line)
}

/// Returns the name of the file of `at`.
fn file_at<'gc>(mc: &Mutation<'gc>, at: Position<'gc>) -> Option<Box<str>> {
    let strings = Strings::new(mc);
    let name: String = match strings.string(at.source) {
        Some(name) => chars(&strings, name).collect(),
        None => String::from_utf8_lossy(SyntaxSource::of(at.source)?.name(mc)?.bytes(mc)).into_owned(),
    };
    Some(name.into_boxed_str())
}

fn name_of<'gc>(mc: &Mutation<'gc>, symbol: Symbol<'gc>) -> Box<str> {
    let name: String = chars(&Strings::new(mc), symbol.name(mc)).collect();
    name.into()
}

/// Creates the sites of the code of one integrated call. A site holds a line of the file that defines the procedure.
pub struct Placer<'gc> {
    /// The name of the file that defines the procedure, as a string value, if known.
    file: Option<Value<'gc>>,
    /// The number of the inlined call that the sites belong to.
    inlined: u32,
    /// The site for the line where the procedure's definition starts. Code whose own line is unknown is there.
    definition: u32,
    /// The site of code in a lambda of the template whose own line is unknown. Code in a lambda is code of the lambda, not of the
    /// inlined call.
    lambda: u32,
    /// The template's frames. Each is recorded as an inlined call when an operation first needs it.
    frames: Vec<(Frame, Option<(Value<'gc>, u32)>)>,
    /// The line, whether it is in a lambda, and the site of the most recently created site. The next operation there reuses it.
    last: Option<((Line, bool), u32)>,
}

impl<'gc> Placer<'gc> {
    /// Records the integration of `inline` at the call at site `call` as an inlined call of the procedure `name`, so a traceback
    /// shows it. Returns `None` if it is not recorded: a thin wrapper of an import, or a call without a name. A procedure of the
    /// module itself (`own`) is always recorded, so no procedure of the program goes missing from a traceback.
    pub fn start(mc: &Mutation<'gc>, sites: &mut Sites<'gc>, inline: &Inline, name: Option<Value<'gc>>, call: u32, own: bool) -> Result<Option<Self>, CompileError> {
        let Some(name) = name.filter(|_| own || !inline.is_wrapper()) else { return Ok(None) };
        let inlined = sites.inline(name, call);
        let (definition, lambda, file) = match &inline.origin {
            // A position whose source is a string holds a line number in `offset`, not a byte offset.
            Some((file, line)) => {
                let file = string::from_str(&Strings::new(mc), file).map_err(|_| CompileError::OutOfMemory)?.value();
                let at = Position { source: file, offset: *line };
                (sites.add_in(at, inlined), sites.add_in(at, 0), Some(file))
            }
            None => match sites.get(call) {
                Some(site) => (sites.add_in(site.at, inlined), sites.add_in(site.at, 0), None),
                None => (0, 0, None),
            },
        };
        let frames = inline.frames.iter().map(|frame| (frame.clone(), None)).collect();
        Ok(Some(Self { file, inlined, definition, lambda, frames, last: None }))
    }

    /// Returns the number of the inlined call.
    pub fn inlined(&self) -> u32 {
        self.inlined
    }

    /// Returns the site of an operation at `line`, `in_lambda` if it is in a lambda of the template. Returns `None` without memory for
    /// a frame's name.
    pub fn site(&mut self, mc: &Mutation<'gc>, sites: &mut Sites<'gc>, line: Line, in_lambda: bool) -> Option<u32> {
        let place = (line, in_lambda);
        if let Some((last, site)) = self.last
            && last == place
        {
            return Some(site);
        }
        let (root, own) = if in_lambda {
            (0, self.lambda)
        } else {
            (self.inlined, self.definition)
        };
        let site = if line.number == 0 {
            own
        } else {
            match self.frame(mc, sites, line.frame, root, own)? {
                Some((file, inlined)) => sites.add_in(Position { source: file, offset: line.number }, inlined),
                None => own,
            }
        };
        self.last = Some((place, site));
        Some(site)
    }

    /// Returns the file and the inlined call of frame `frame`, as [`Placer::recorded`] does. Records the frame and the frames around it
    /// that are not yet recorded, under `root`. A call in the procedure's own code with no file is at `own`. Returns `None` without
    /// memory for a name.
    fn frame(&mut self, mc: &Mutation<'gc>, sites: &mut Sites<'gc>, frame: u32, root: u32, own: u32) -> Option<Option<(Value<'gc>, u32)>> {
        // The frames from `frame` outward that are not recorded yet. A frame's call is in an earlier frame. A template from a damaged
        // image may break this, and then the call is taken to be in the procedure's own code.
        let mut chain = Vec::new();
        let mut at = frame as usize;
        while let Some((entry, None)) = self.frames.get(at.wrapping_sub(1)) {
            chain.push(at - 1);
            let outer = entry.call.frame as usize;
            if outer >= at {
                break;
            }
            at = outer;
        }
        let strings = Strings::new(mc);
        for index in chain.into_iter().rev() {
            let (entry, _) = &self.frames[index];
            let call = match self.recorded(entry.call.frame, root) {
                Some((outer, outer_inlined)) => sites.add_in(Position { source: outer, offset: entry.call.number }, outer_inlined),
                None => own,
            };
            let name = interned(mc, &entry.name, false)?;
            let file = string::from_str(&strings, &entry.file).ok()?.value();
            let inlined = sites.inline(name, call);
            self.frames[index].1 = Some((file, inlined));
        }
        Some(self.recorded(frame, root))
    }

    /// Returns the file and the inlined call of frame `frame` if it is recorded. Otherwise returns the procedure's own file, if known,
    /// under `root`.
    fn recorded(&self, frame: u32, root: u32) -> Option<(Value<'gc>, u32)> {
        match self.frames.get((frame as usize).wrapping_sub(1)) {
            Some((_, Some(made))) => Some(*made),
            _ => self.file.map(|file| (file, root)),
        }
    }
}

/// The state of [`Inline::is_valid`].
struct Check<'i> {
    inline: &'i Inline,
    /// Whether each node has a parent.
    seen: Vec<bool>,
    /// Whether each function is made.
    made: Vec<bool>,
    /// The functions to check, with the node that makes each. Function 0 is the procedure.
    functions: Vec<(u32, Option<usize>)>,
}

impl Check<'_> {
    fn run(&mut self) -> bool {
        let count = self.inline.nodes.len();
        let mut index = 0;
        loop {
            while let Some((function, parent)) = self.functions.pop() {
                if !self.function(function, parent) {
                    return false;
                }
            }
            if index == count {
                return true;
            }
            if !self.seen[index] || !self.node(index) {
                return false;
            }
            index += 1;
        }
    }

    fn local(&self, local: u32) -> bool {
        local < self.inline.locals
    }

    /// Records `node` as a child of `parent`, or as the body of a clause of the procedure if `parent` is `None`.
    fn child(&mut self, node: u32, parent: Option<usize>) -> bool {
        let index = node as usize;
        if index >= self.seen.len() || parent.is_some_and(|parent| index <= parent) || self.seen[index] {
            return false;
        }
        self.seen[index] = true;
        true
    }

    fn ids(&self, range: Range) -> Option<&[u32]> {
        if range.within(self.inline.ids.len()) {
            Some(&self.inline.ids[range.indices()])
        } else {
            None
        }
    }

    /// Checks function `function`, made by node `parent`.
    fn function(&mut self, function: u32, parent: Option<usize>) -> bool {
        let inline = self.inline;
        let index = function as usize;
        if index >= inline.functions.len() || (index == 0) != parent.is_none() || self.made[index] {
            return false;
        }
        self.made[index] = true;
        let clauses = inline.functions[index].clauses;
        if !clauses.within(inline.clauses.len()) {
            return false;
        }
        for clause in &inline.clauses[clauses.indices()] {
            if !clause.params.within(inline.vars.len()) || clause.optional > clause.params.len || !clause.rest.is_none_or(|rest| self.local(rest)) {
                return false;
            }
            if !inline.vars[clause.params.indices()].iter().all(|&var| self.local(var)) {
                return false;
            }
            // Only the procedure's own clauses may be too big to store.
            let unstored = clause.body == NO_BODY && parent.is_none();
            if !unstored && !self.child(clause.body, parent) {
                return false;
            }
        }
        true
    }

    /// Checks node `index`, and records its children.
    fn node(&mut self, index: usize) -> bool {
        let inline = self.inline;
        let mut children = Vec::new();
        match inline.nodes[index] {
            Stored::Quote(Constant::Immediate(_)) | Stored::Slot(_) => {}
            Stored::Quote(Constant::Pooled(entry)) => {
                if entry as usize >= inline.pool.len() {
                    return false;
                }
            }
            Stored::Ref(var) => {
                if !self.local(var) {
                    return false;
                }
            }
            Stored::If(test, then, other) => children.extend([test, then, other]),
            Stored::Switch(at, arms, other) => {
                let Some(arms) = self.ids(arms) else { return false };
                children.push(at);
                children.extend_from_slice(arms);
                children.push(other);
            }
            Stored::Seq(first, second) => children.extend([first, second]),
            Stored::Outside(_, call) => children.push(call),
            Stored::Guard(var, _, body, handler) => {
                if !self.local(var) {
                    return false;
                }
                children.extend([body, handler]);
            }
            Stored::Let(binds, body) => {
                if !binds.within(inline.binds.len()) {
                    return false;
                }
                for &bind in &inline.binds[binds.indices()] {
                    match bind {
                        StoredBind::Val(var, init) => {
                            if !self.local(var) {
                                return false;
                            }
                            children.push(init);
                        }
                        StoredBind::Fix(group) => {
                            if !group.within(inline.groups.len()) {
                                return false;
                            }
                            for &(var, made) in &inline.groups[group.indices()] {
                                if !self.local(var) {
                                    return false;
                                }
                                self.functions.push((made, Some(index)));
                            }
                        }
                    }
                }
                children.push(body);
            }
            Stored::Set(var, value) => {
                if !self.local(var) {
                    return false;
                }
                children.push(value);
            }
            Stored::App(callee, args) => {
                let Some(args) = self.ids(args) else { return false };
                children.push(callee);
                children.extend_from_slice(args);
            }
            Stored::Lambda(made) => self.functions.push((made, Some(index))),
            Stored::Intrinsic(prim, args) => {
                let Some(args) = self.ids(args) else { return false };
                if !prim.takes(args.len()) {
                    return false;
                }
                children.extend_from_slice(args);
            }
            Stored::ApplyIntrinsic(_, args) => {
                let Some(args) = self.ids(args) else { return false };
                children.extend_from_slice(args);
            }
        }
        for node in children {
            if !self.child(node, Some(index)) {
                return false;
            }
        }
        true
    }
}
