//! The `language!` macro generates an IR's node table and traversal support. Each language module
//! supplies its own records and validation rules.

/// Generates a node table in the invoking module, with private constructors for its distinct node,
/// span, and function IDs.
///
/// - `table` names the table type, after the visibility of the generated items; `scope` creates a table with a fresh lifetime brand.
/// - `node` declares named node fields. Field order determines the traversal order of children
///   within the current frame.
/// - `functions` declares the function records, their ID type, insertion method, and the list of their clauses. A function record
///   has a field of that name: a span of its clauses. Each clause has a `body` field. The clauses get a list of their own, sized
///   like the functions, as most functions have one clause.
/// - `lists` declares the element types supported by spans.
/// - `leaves` declares field types with no children in the current frame.
///
/// Additional compound types implement the generated `Children` trait to expose child nodes, or
/// `Bodies` to expose function bodies. Function IDs implement neither: entering a function body
/// crosses a frame boundary.
macro_rules! language {
    (
        $(#[$table_meta:meta])*
        $vis:vis table $table:ident;
        $(#[$node_meta:meta])*
        node $node:ident {
            $( $(#[$variant_meta:meta])* $variant:ident ( $($field:ident: $ty:ty),* ) ),* $(,)?
        }
        functions $functions:ident: $function:ty, $fun:ident, $add_function:ident, clauses $clauses:ident: $clause:ty;
        lists { $($list:ident: $item:ty),* $(,)? }
        leaves { $($leaf:ty),* $(,)? }
    ) => {
        /// An invariant lifetime marker that prevents IDs from different tables from being mixed. Only
        /// [`scope`] introduces the brand.
        type Brand<'id> = std::marker::PhantomData<fn(&'id ()) -> &'id ()>;

        /// Identifies a node in the table branded `'id`.
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        $vis struct Id<'id>(u32, Brand<'id>);

        /// Identifies a function in the table branded `'id`.
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        $vis struct $fun<'id>(u32, Brand<'id>);

        /// A contiguous range of elements in one of the table's lists.
        $vis struct Span<'id, T> {
            start: u32,
            len: u32,
            of: std::marker::PhantomData<(Brand<'id>, fn() -> T)>,
        }

        impl<T> Clone for Span<'_, T> {
            fn clone(&self) -> Self {
                *self
            }
        }

        impl<T> Copy for Span<'_, T> {}

        impl Id<'_> {
            /// Returns the position of the node in the table. A table that is copied in order gives each node the same position.
            #[allow(dead_code)]
            $vis fn index(self) -> u32 {
                self.0
            }
        }

        impl $fun<'_> {
            /// Returns the position of the function in the table.
            #[allow(dead_code)]
            $vis fn index(self) -> u32 {
                self.0
            }
        }

        impl<T> Span<'_, T> {
            /// Returns the position of the first element in its list, and the number of elements.
            #[allow(dead_code)]
            $vis fn range(self) -> (u32, u32) {
                (self.start, self.len)
            }
        }

        impl std::fmt::Debug for Id<'_> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "#{}", self.0)
            }
        }

        impl std::fmt::Debug for $fun<'_> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "fn#{}", self.0)
            }
        }

        impl<T> std::fmt::Debug for Span<'_, T> {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "{}..{}", self.start, self.start + self.len)
            }
        }

        $(#[$node_meta])*
        #[derive(Clone, Copy, Debug)]
        $vis enum $node<'id, 'gc> {
            $( $(#[$variant_meta])* $variant($($ty),*), )*
        }

        $(#[$table_meta])*
        $vis struct $table<'id, 'gc> {
            nodes: Vec<$node<'id, 'gc>>,
            /// The source site of each node, parallel to `nodes`: an index into the compilation's [`Sites`](crate::front::ir::Sites), or 0 for a node with no known position.
            sites: Vec<u32>,
            /// The site given to each node as it is added.
            current: u32,
            $functions: Vec<$function>,
            $clauses: Vec<$clause>,
            $($list: Vec<$item>,)*
        }

        /// An element type supported by [`Span`], stored in its own list within the table.
        $vis trait Item<'id, 'gc>: Copy {
            fn all<'t>(tree: &'t $table<'id, 'gc>) -> &'t Vec<Self>;
            #[allow(dead_code)]
            fn all_mut<'t>(tree: &'t mut $table<'id, 'gc>) -> &'t mut Vec<Self>;
        }

        impl<'id, 'gc> Item<'id, 'gc> for $clause {
            fn all<'t>(tree: &'t $table<'id, 'gc>) -> &'t Vec<Self> {
                &tree.$clauses
            }
            fn all_mut<'t>(tree: &'t mut $table<'id, 'gc>) -> &'t mut Vec<Self> {
                &mut tree.$clauses
            }
        }

        $(
            impl<'id, 'gc> Item<'id, 'gc> for $item {
                fn all<'t>(tree: &'t $table<'id, 'gc>) -> &'t Vec<Self> {
                    &tree.$list
                }
                fn all_mut<'t>(tree: &'t mut $table<'id, 'gc>) -> &'t mut Vec<Self> {
                    &mut tree.$list
                }
            }
        )*

        /// Passes child node IDs in the current frame to `visit`, in evaluation order.
        $vis trait Children<'id, 'gc>: Copy {
            fn each(self, tree: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>));
        }

        impl<'id, 'gc> Children<'id, 'gc> for Id<'id> {
            fn each(self, _: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
                visit(self);
            }
        }

        impl<'id, 'gc, T: Item<'id, 'gc> + Children<'id, 'gc>> Children<'id, 'gc> for Span<'id, T> {
            fn each(self, tree: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
                for &item in &tree[self] {
                    item.each(tree, visit);
                }
            }
        }

        $(
            impl<'id, 'gc> Children<'id, 'gc> for $leaf {
                fn each(self, _: &$table<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
            }
        )*

        impl<'id, 'gc> Children<'id, 'gc> for $fun<'id> {
            fn each(self, _: &$table<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
        }

        /// Passes referenced function bodies to `visit`.
        $vis trait Bodies<'id, 'gc>: Copy {
            fn bodies(self, tree: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>));
        }

        impl<'id, 'gc> Bodies<'id, 'gc> for Id<'id> {
            fn bodies(self, _: &$table<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
        }

        impl<'id, 'gc> Bodies<'id, 'gc> for $fun<'id> {
            fn bodies(self, tree: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
                for clause in &tree[tree[self].$clauses] {
                    visit(clause.body);
                }
            }
        }

        impl<'id, 'gc, T: Item<'id, 'gc> + Bodies<'id, 'gc>> Bodies<'id, 'gc> for Span<'id, T> {
            fn bodies(self, tree: &$table<'id, 'gc>, visit: &mut impl FnMut(Id<'id>)) {
                for &item in &tree[self] {
                    item.bodies(tree, visit);
                }
            }
        }

        $(
            impl<'id, 'gc> Bodies<'id, 'gc> for $leaf {
                fn bodies(self, _: &$table<'id, 'gc>, _: &mut impl FnMut(Id<'id>)) {}
            }
        )*

        /// Calls `callback` with a new empty table and a fresh lifetime brand.
        #[allow(dead_code)]
        $vis fn scope<'gc, R>(callback: impl for<'id> FnOnce($table<'id, 'gc>) -> R) -> R {
            scope_sized($crate::front::ir::Sizes::default(), callback)
        }

        /// Creates a table like [`scope`], with room for `sizes`.
        #[allow(dead_code)]
        $vis fn scope_sized<'gc, R>(sizes: $crate::front::ir::Sizes, callback: impl for<'id> FnOnce($table<'id, 'gc>) -> R) -> R {
            callback($table {
                nodes: Vec::with_capacity(sizes.nodes),
                sites: Vec::with_capacity(sizes.nodes),
                current: 0,
                $functions: Vec::with_capacity(sizes.functions),
                $clauses: Vec::with_capacity(sizes.functions),
                $($list: Vec::with_capacity(sizes.items),)*
            })
        }

        #[allow(dead_code)]
        fn count(number: usize) -> u32 {
            u32::try_from(number).expect("fewer than 2^32 of each kind of node")
        }

        // Not every table uses every operation.
        #[allow(dead_code)]
        impl<'id, 'gc> $table<'id, 'gc> {
            /// Returns the nodes in the order they were added, as [`Id::index`] numbers them.
            #[allow(dead_code)]
            $vis fn nodes(&self) -> &[$node<'id, 'gc>] {
                &self.nodes
            }

            /// Returns the source site of each node, parallel to [`nodes`](Self::nodes).
            #[allow(dead_code)]
            $vis fn sites(&self) -> &[u32] {
                &self.sites
            }

            /// Returns the functions in the order they were added.
            #[allow(dead_code)]
            $vis fn $functions(&self) -> &[$function] {
                &self.$functions
            }

            /// Returns all elements of the list of `T`, in the order they were added.
            #[allow(dead_code)]
            $vis fn items<T: Item<'id, 'gc>>(&self) -> &[T] {
                T::all(self)
            }

            /// Returns how many nodes, functions and list elements the table holds.
            #[allow(dead_code)]
            $vis fn sizes(&self) -> $crate::front::ir::Sizes {
                let mut items = 0;
                $(items = items.max(self.$list.len());)*
                $crate::front::ir::Sizes { nodes: self.nodes.len(), functions: self.$functions.len(), items }
            }

            /// Returns the bytes that the table's entries take.
            #[allow(dead_code)]
            $vis fn bytes(&self) -> usize {
                let mut bytes = size_of_val(self.nodes.as_slice()) + size_of_val(self.sites.as_slice());
                bytes += size_of_val(self.$functions.as_slice()) + size_of_val(self.$clauses.as_slice());
                $(bytes += size_of_val(self.$list.as_slice());)*
                bytes
            }

            $vis fn add(&mut self, node: $node<'id, 'gc>) -> Id<'id> {
                let id = Id(count(self.nodes.len()), std::marker::PhantomData);
                self.nodes.push(node);
                self.sites.push(self.current);
                id
            }

            /// Sets the source site for nodes added from now on. A pass calls this with the site of the node it is translating, so that the nodes it builds for that node report the same source position.
            #[allow(dead_code)]
            $vis fn at(&mut self, site: u32) {
                self.current = site;
            }

            /// Returns the source site that newly added nodes receive.
            #[allow(dead_code)]
            $vis fn current(&self) -> u32 {
                self.current
            }

            /// Returns the source site of the node `id`, or 0 if it has none.
            #[allow(dead_code)]
            $vis fn site(&self, id: Id<'id>) -> u32 {
                self.sites[id.0 as usize]
            }

            /// Replaces the source site of the node `id`.
            #[allow(dead_code)]
            $vis fn set_site(&mut self, id: Id<'id>, site: u32) {
                self.sites[id.0 as usize] = site;
            }

            /// Replaces the node at `id` during an in-place rewrite.
            #[allow(dead_code)]
            $vis fn set(&mut self, id: Id<'id>, node: $node<'id, 'gc>) {
                self.nodes[id.0 as usize] = node;
            }

            $vis fn $add_function(&mut self, function: $function) -> $fun<'id> {
                let fun = $fun(count(self.$functions.len()), std::marker::PhantomData);
                self.$functions.push(function);
                fun
            }

            $vis fn list<T: Item<'id, 'gc>>(&mut self, items: impl IntoIterator<Item = T>) -> Span<'id, T> {
                let all = T::all_mut(self);
                let start = all.len();
                all.extend(items);
                Span { start: count(start), len: count(all.len() - start), of: std::marker::PhantomData }
            }

            /// Visits `id`'s children in evaluation order within the current function frame. Excludes nested
            /// function bodies.
            $vis fn children(&self, id: Id<'id>, mut visit: impl FnMut(Id<'id>)) {
                match self[id] {
                    $( $node::$variant($($field),*) => { $( Children::each($field, self, &mut visit); )* } )*
                }
            }

            /// Visits the bodies of functions referenced by `id`, each of which belongs to a separate frame.
            #[allow(dead_code)]
            $vis fn bodies(&self, id: Id<'id>, mut visit: impl FnMut(Id<'id>)) {
                match self[id] {
                    $( $node::$variant($($field),*) => { $( Bodies::bodies($field, self, &mut visit); )* } )*
                }
            }

            /// Iterates over nodes reachable from `root` in the same frame, visiting each parent before its
            /// children and preserving child evaluation order.
            #[allow(dead_code)]
            $vis fn frame(&self, root: Id<'id>) -> Frame<'_, 'id, 'gc> {
                Frame { tree: self, next: Some(root), stack: Vec::new(), deep: false }
            }

            /// Traverses as [`frame`](Self::frame) does, but also enters nested functions after the nodes that
            /// reference them.
            #[allow(dead_code)]
            $vis fn deep(&self, root: Id<'id>) -> Frame<'_, 'id, 'gc> {
                Frame { tree: self, next: Some(root), stack: Vec::new(), deep: true }
            }
        }

        impl<'id, 'gc> std::ops::Index<Id<'id>> for $table<'id, 'gc> {
            type Output = $node<'id, 'gc>;

            fn index(&self, id: Id<'id>) -> &$node<'id, 'gc> {
                &self.nodes[id.0 as usize]
            }
        }

        impl<'id, 'gc> std::ops::Index<$fun<'id>> for $table<'id, 'gc> {
            type Output = $function;

            fn index(&self, fun: $fun<'id>) -> &$function {
                &self.$functions[fun.0 as usize]
            }
        }

        impl<'id, 'gc> std::ops::IndexMut<$fun<'id>> for $table<'id, 'gc> {
            fn index_mut(&mut self, fun: $fun<'id>) -> &mut $function {
                &mut self.$functions[fun.0 as usize]
            }
        }

        impl<'id, 'gc, T: Item<'id, 'gc>> std::ops::Index<Span<'id, T>> for $table<'id, 'gc> {
            type Output = [T];

            fn index(&self, span: Span<'id, T>) -> &[T] {
                &T::all(self)[span.start as usize..][..span.len as usize]
            }
        }

        /// An iterator for a single function frame, or for that frame and nested functions when created by
        /// `deep`.
        $vis struct Frame<'t, 'id, 'gc> {
            tree: &'t $table<'id, 'gc>,
            next: Option<Id<'id>>,
            stack: Vec<Id<'id>>,
            deep: bool,
        }

        impl<'id> Iterator for Frame<'_, 'id, '_> {
            type Item = Id<'id>;

            fn next(&mut self) -> Option<Id<'id>> {
                let id = self.next.take().or_else(|| self.stack.pop())?;
                let at = self.stack.len();
                self.tree.children(id, |child| self.stack.push(child));
                if self.deep {
                    self.tree.bodies(id, |body| self.stack.push(body));
                }
                self.stack[at..].reverse();
                Some(id)
            }
        }
    };
}

pub(crate) use language;
