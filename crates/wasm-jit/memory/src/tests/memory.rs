use super::*;

struct TestHost;

struct TestCtx<'gc> {
    words: &'gc [Cell<u64>],
    calls: Cell<usize>,
}

impl Host for TestHost {
    type Context<'gc> = TestCtx<'gc>;
}

#[test]
fn wasm_reads_and_writes_arena_words_directly() {
    let arena: Vec<Cell<u64>> = (0..PAGE_WORDS).map(|i| Cell::new(i as u64)).collect();
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");
    assert_eq!(store.word_len(), PAGE_WORDS);

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (func (export "add_word") (param $idx i32) (param $delta i64) (result i64)
            (local $addr i32)
            (local $next i64)
            (local.set $addr (i32.shl (local.get $idx) (i32.const 3)))
            (local.set $next (i64.add (i64.load (local.get $addr)) (local.get $delta)))
            (i64.store (local.get $addr) (local.get $next))
            (local.get $next)))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define memory");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let add_word = store.get_typed_func::<(i32, i64), i64>(instance, "add_word").expect("func");

    let ctx = TestCtx { words: &arena, calls: Cell::new(0) };
    let got = store.enter(&ctx, |s| s.call(&add_word, (7, 100))).expect("call");
    assert_eq!(got, 107);
    assert_eq!(arena[7].get(), 107);
}

#[test]
fn wasm_trampolines_out_to_rust_with_non_static_context() {
    let arena: Vec<Cell<u64>> = vec![Cell::new(0); PAGE_WORDS];
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (import "env" "bump" (func $bump (param i32) (result i64)))
          (func (export "run") (param $idx i32) (result i64)
            (i64.store (i32.shl (local.get $idx) (i32.const 3)) (i64.const 41))
            (call $bump (local.get $idx))))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define memory");
    linker
        .func_wrap("env", "bump", |_call: HostCall<'_, '_, TestHost>, ctx: &TestCtx<'_>, idx: i32| {
            ctx.calls.set(ctx.calls.get() + 1);
            let slot = &ctx.words[idx as usize];
            let next = slot.get() + 1;
            slot.set(next);
            Ok(next)
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let run = store.get_typed_func::<i32, i64>(instance, "run").expect("func");

    let ctx = TestCtx { words: &arena, calls: Cell::new(0) };
    let result = store.enter(&ctx, |s| s.call(&run, 3)).expect("call");
    assert_eq!(result, 42);
    assert_eq!(ctx.calls.get(), 1);
    assert_eq!(arena[3].get(), 42);
}

#[test]
fn wasm_rust_wasm_reentrancy_works_safely() {
    let arena: Vec<Cell<u64>> = vec![Cell::new(0); PAGE_WORDS];
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (import "env" "bounce" (func $bounce (param i32) (result i64)))
          (func (export "inner") (param $idx i32) (result i64)
            (local $addr i32)
            (local $next i64)
            (local.set $addr (i32.shl (local.get $idx) (i32.const 3)))
            (local.set $next (i64.add (i64.load (local.get $addr)) (i64.const 10)))
            (i64.store (local.get $addr) (local.get $next))
            (local.get $next))
          (func (export "outer") (param $idx i32) (result i64)
            (i64.store (i32.shl (local.get $idx) (i32.const 3)) (i64.const 5))
            (call $bounce (local.get $idx))))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define memory");
    linker
        .func_wrap("env", "bounce", |mut call: HostCall<'_, '_, TestHost>, ctx: &TestCtx<'_>, idx: i32| {
            ctx.calls.set(ctx.calls.get() + 1);
            call.reenter(ctx, |scope| {
                let inner = scope.get_export_func::<i32, i64>("inner").map_err(wasmtime::Error::new)?;
                scope.call(&inner, idx).map_err(wasmtime::Error::new)
            })
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let outer = store.get_typed_func::<i32, i64>(instance, "outer").expect("func");

    let ctx = TestCtx { words: &arena, calls: Cell::new(0) };
    let result = store.enter(&ctx, |s| s.call(&outer, 2)).expect("call");
    assert_eq!(result, 15);
    assert_eq!(ctx.calls.get(), 1);
    assert_eq!(arena[2].get(), 15);
}

#[test]
fn calling_host_import_outside_enter_traps_cleanly() {
    let arena: Vec<Cell<u64>> = vec![Cell::new(0); PAGE_WORDS];
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "ping" (func $ping))
          (func (export "go") (call $ping)))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker
        .func_wrap("env", "ping", |_call: HostCall<'_, '_, TestHost>, ctx: &TestCtx<'_>| {
            ctx.calls.set(ctx.calls.get() + 1);
            Ok(())
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let go = store.get_typed_func::<(), ()>(instance, "go").expect("func");

    let err = store.call_without_host(&go, ()).expect_err("must trap outside enter");
    assert!(format!("{err:#}").contains("outside `ArenaStore::enter`"), "{err:#}");
}

#[test]
fn rejects_arena_smaller_than_one_wasm_page() {
    let tiny: Vec<Cell<u64>> = vec![Cell::new(0); 16];
    let engine = ArenaEngine::default_engine().expect("engine");
    let err = ArenaStore::<TestHost>::new(&engine, &tiny).err().expect("too small");
    assert!(matches!(err, Error::ArenaTooSmall { words: 16 }));
}

#[test]
fn multiple_arena_stores_coexist_on_one_thread() {
    let arena_a: Vec<Cell<u64>> = vec![Cell::new(10); PAGE_WORDS];
    let arena_b: Vec<Cell<u64>> = vec![Cell::new(20); PAGE_WORDS];
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store_a = ArenaStore::<TestHost>::new(&engine, &arena_a).expect("store_a");
    let mut store_b = ArenaStore::<TestHost>::new(&engine, &arena_b).expect("store_b");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (func (export "inc0") (result i64)
            (local $v i64)
            (local.set $v (i64.add (i64.load (i32.const 0)) (i64.const 1)))
            (i64.store (i32.const 0) (local.get $v))
            (local.get $v)))
        "#,
    )
    .expect("module");

    let mut linker_a = engine.linker::<TestHost>();
    linker_a.define_memory(&store_a, "env", "memory").expect("define a");
    let inst_a = linker_a.instantiate(&mut store_a, &module).expect("inst a");
    let inc_a = store_a.get_typed_func::<(), i64>(inst_a, "inc0").expect("fn a");

    let mut linker_b = engine.linker::<TestHost>();
    linker_b.define_memory(&store_b, "env", "memory").expect("define b");
    let inst_b = linker_b.instantiate(&mut store_b, &module).expect("inst b");
    let inc_b = store_b.get_typed_func::<(), i64>(inst_b, "inc0").expect("fn b");

    let ctx_a = TestCtx { words: &arena_a, calls: Cell::new(0) };
    let ctx_b = TestCtx { words: &arena_b, calls: Cell::new(0) };
    assert_eq!(store_a.enter(&ctx_a, |s| s.call(&inc_a, ())).expect("a"), 11);
    assert_eq!(store_b.enter(&ctx_b, |s| s.call(&inc_b, ())).expect("b"), 21);
    assert_eq!((arena_a[0].get(), arena_b[0].get()), (11, 21));
}

#[cfg(all(feature = "guard-pages", unix))]
#[test]
fn guarded_arena_reads_writes_and_traps_oob_via_guard_pages() {
    let region = GuardedRegion::new(PAGE_WORDS).expect("guarded region");
    region.words()[5].set(100);
    let engine = ArenaEngine::default_guarded().expect("guarded engine");
    assert!(engine.is_guarded());
    let mut store = ArenaStore::<TestHost>::new_guarded(&engine, &region).expect("guarded store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (func (export "load_at") (param $addr i32) (result i64)
            (i64.load (local.get $addr)))
          (func (export "store_at") (param $addr i32) (param $val i64)
            (i64.store (local.get $addr) (local.get $val))))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define memory");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let load_at = store.get_typed_func::<i32, i64>(instance, "load_at").expect("load_at");
    let store_at = store.get_typed_func::<(i32, i64), ()>(instance, "store_at").expect("store_at");

    let ctx = TestCtx { words: region.words(), calls: Cell::new(0) };
    assert_eq!(store.enter(&ctx, |s| s.call(&load_at, 5 * 8)).expect("in-bounds load"), 100);
    store.enter(&ctx, |s| s.call(&store_at, (5 * 8, 250))).expect("in-bounds store");
    assert_eq!(region.words()[5].get(), 250);

    // Reading at byte offset `PAGE_BYTES` hits the `PROT_NONE` guard page and must trap.
    let err = store.enter(&ctx, |s| s.call(&load_at, PAGE_BYTES as i32)).expect_err("oob must trap");
    assert!(format!("{err:#}").contains("out of bounds"), "{err:#}");
}

#[cfg(all(feature = "guard-pages", unix))]
#[test]
fn guarded_engine_rejects_unguarded_slice() {
    let arena: Vec<Cell<u64>> = vec![Cell::new(0); PAGE_WORDS];
    let engine = ArenaEngine::default_guarded().expect("guarded engine");
    let err = ArenaStore::<TestHost>::new(&engine, &arena).err().expect("must reject plain slice");
    assert!(matches!(err, Error::GuardedRegionRequired));
}

#[cfg(all(feature = "mmap", unix))]
#[test]
fn shared_store_survives_region_release_and_owner_drop() {
    let region = SharedRegion::new(PAGE_WORDS * 2).expect("shared region");
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<TestHost>::from_shared(&engine, region.clone()).expect("shared store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 2))
          (func (export "inc0") (result i64)
            (local $v i64)
            (local.set $v (i64.add (i64.load (i32.const 0)) (i64.const 1)))
            (i64.store (i32.const 0) (local.get $v))
            (local.get $v)))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define");
    let instance = linker.instantiate(&mut store, &module).expect("inst");
    let inc0 = store.get_typed_func::<(), i64>(instance, "inc0").expect("fn");

    let ctx = TestCtx { words: region.words(), calls: Cell::new(0) };
    assert_eq!(store.enter(&ctx, |s| s.call(&inc0, ())).expect("step 1"), 1);
    assert_eq!(region.words()[0].get(), 1);

    // Release the first Wasm page to the OS between steps; the store stays alive and valid.
    assert_eq!(region.release(0..PAGE_WORDS), 0..PAGE_WORDS);
    assert_eq!(region.words()[0].get(), 0);
    assert_eq!(store.enter(&ctx, |s| s.call(&inc0, ())).expect("step 2"), 1);

    // Drop the caller's handle; the store still keeps the mapping alive.
    let empty: [Cell<u64>; 0] = [];
    drop(region);
    let ctx2 = TestCtx { words: &empty, calls: Cell::new(0) };
    assert_eq!(store.enter(&ctx2, |s| s.call(&inc0, ())).expect("step 3"), 2);
}

#[cfg(all(feature = "guard-pages", unix))]
#[test]
fn shared_guarded_store_survives_release_and_traps_oob() {
    let region = SharedRegion::new_guarded(PAGE_WORDS).expect("shared guarded");
    let engine = ArenaEngine::default_guarded().expect("guarded engine");
    let mut store = ArenaStore::<TestHost>::from_shared(&engine, region.clone()).expect("shared guarded store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (func (export "load_at") (param $addr i32) (result i64)
            (i64.load (local.get $addr)))
          (func (export "store_at") (param $addr i32) (param $val i64)
            (i64.store (local.get $addr) (local.get $val))))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<TestHost>();
    linker.define_memory(&store, "env", "memory").expect("define");
    let instance = linker.instantiate(&mut store, &module).expect("inst");
    let load_at = store.get_typed_func::<i32, i64>(instance, "load_at").expect("load_at");
    let store_at = store.get_typed_func::<(i32, i64), ()>(instance, "store_at").expect("store_at");

    let ctx = TestCtx { words: region.words(), calls: Cell::new(0) };
    store.enter(&ctx, |s| s.call(&store_at, (0, 55))).expect("store");
    assert_eq!(region.release(0..PAGE_WORDS), 0..PAGE_WORDS);
    assert_eq!(store.enter(&ctx, |s| s.call(&load_at, 0)).expect("load after release"), 0);

    let err = store.enter(&ctx, |s| s.call(&load_at, PAGE_BYTES as i32)).expect_err("oob must trap");
    assert!(format!("{err:#}").contains("out of bounds"), "{err:#}");

    // Guarded engine rejects unguarded SharedRegion.
    let unguarded = SharedRegion::new(PAGE_WORDS).expect("unguarded");
    let err = ArenaStore::<TestHost>::from_shared(&engine, unguarded).err().expect("reject unguarded");
    assert!(matches!(err, Error::GuardedRegionRequired));
}

#[test]
fn start_function_calls_host_when_instantiated_inside_enter() {
    let arena: Vec<Cell<u64>> = vec![Cell::new(0); PAGE_WORDS];
    let engine = ArenaEngine::default_engine().expect("engine");
    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (import "env" "bump" (func $bump (param i32) (result i64)))
          (func $start (drop (call $bump (i32.const 3))))
          (start $start))
        "#,
    )
    .expect("module");
    let mut linker = engine.linker::<TestHost>();
    linker
        .func_wrap("env", "bump", |_call: HostCall<'_, '_, TestHost>, ctx: &TestCtx<'_>, idx: i32| {
            ctx.calls.set(ctx.calls.get() + 1);
            let slot = &ctx.words[idx as usize];
            slot.set(slot.get() + 1);
            Ok(slot.get() as i64)
        })
        .expect("wrap");

    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");
    linker.define_memory(&store, "env", "memory").expect("define memory");
    assert!(linker.instantiate(&mut store, &module).is_err(), "no context outside enter");
    assert_eq!(arena[3].get(), 0);

    let ctx = TestCtx { words: &arena, calls: Cell::new(0) };
    store.enter(&ctx, |scope| scope.instantiate(&linker, &module)).expect("instantiate inside enter");
    assert_eq!(ctx.calls.get(), 1);
    assert_eq!(arena[3].get(), 1);
}

#[cfg(all(feature = "mmap", unix))]
#[test]
fn live_arena_and_shared_wasm_store_interoperate_across_collections() {
    use ragwort_types::gc::{Arena, Mutation, Value};
    use ragwort_types::pair::Pairs;

    struct ArenaHost;
    impl Host for ArenaHost {
        type Context<'gc> = Mutation<'gc>;
    }

    let mut arena = Arena::try_new_shared(2 << 20, 2).expect("shared arena");
    let shared = arena.shared_region().expect("shared handle");
    let engine = ArenaEngine::default_engine().expect("engine");
    let mut store = ArenaStore::<ArenaHost>::from_shared(&engine, shared).expect("shared store");

    let module = wasmtime::Module::new(
        engine.engine(),
        r#"
        (module
          (import "env" "memory" (memory 1))
          (import "env" "alloc_pair" (func $alloc_pair (param i64 i64) (result i64)))
          (func (export "read_word") (param $word_idx i32) (result i64)
            (i64.load (i32.shl (local.get $word_idx) (i32.const 3))))
          (func (export "make_pair") (param $a i64) (param $b i64) (result i64)
            (call $alloc_pair (local.get $a) (local.get $b))))
        "#,
    )
    .expect("module");

    let mut linker = engine.linker::<ArenaHost>();
    linker.define_memory(&store, "env", "memory").expect("define memory");
    linker
        .func_wrap("env", "alloc_pair", |_call: HostCall<'_, '_, ArenaHost>, mc: &Mutation<'_>, a: i64, b: i64| {
            let p = Pairs::new(mc)
                .cons(Value::fixnum(a).expect("fixnum"), Value::fixnum(b).expect("fixnum"))
                .map_err(|_| wasmtime::format_err!("oom"))?;
            let val = p.value(mc);
            mc.set_root(0, val);
            Ok(val.to_bits() as i64)
        })
        .expect("wrap");

    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let read_word = store.get_typed_func::<i32, i64>(instance, "read_word").expect("read_word");
    let make_pair = store.get_typed_func::<(i64, i64), i64>(instance, "make_pair").expect("make_pair");

    // Step 1: Wasm calls into Ragwort to allocate a Pair in the arena, then reads its car word directly.
    arena
        .step(|mc| {
            let bits = store.enter(mc, |s| s.call(&make_pair, (10, 20))).expect("make_pair") as u64;
            let pair_idx = (bits >> 32) as i32;
            let car_bits = store.enter(mc, |s| s.call(&read_word, pair_idx + 1)).expect("read_word") as u64;
            assert_eq!(Value::from_bits(car_bits).as_fixnum(), Some(10));
        })
        .expect("step 1");

    // Trigger evacuating GC + trim (releases unused pages to OS) while `store` stays alive!
    arena.set_evacuate_all(true);
    arena.collect();
    arena.trim();

    // Step 2: The same live `ArenaStore` still reads the relocated Pair from the arena cleanly.
    arena
        .step(|mc| {
            let root = mc.root(0);
            let pair_idx = (root.to_bits() >> 32) as i32;
            let car_bits = store.enter(mc, |s| s.call(&read_word, pair_idx + 1)).expect("read_word after gc") as u64;
            let cdr_bits = store.enter(mc, |s| s.call(&read_word, pair_idx + 2)).expect("read_word after gc") as u64;
            assert_eq!(Value::from_bits(car_bits).as_fixnum(), Some(10));
            assert_eq!(Value::from_bits(cdr_bits).as_fixnum(), Some(20));
        })
        .expect("step 2");
}
