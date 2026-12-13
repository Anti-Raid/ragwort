use super::*;

struct TestHost;

struct TestCtx<'gc> {
    words: &'gc [Cell<u64>],
    calls: usize,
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
    let add_word = instance.get_typed_func::<(i32, i64), i64>(&mut store, "add_word").expect("func");

    let mut ctx = TestCtx { words: &arena, calls: 0 };
    let got = store.enter(&mut ctx, |s| add_word.call(s, (7, 100))).expect("call");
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
        .func_wrap("env", "bump", |_call: HostCall<'_, '_, TestHost>, ctx: &mut TestCtx<'_>, idx: i32| {
            ctx.calls += 1;
            let slot = &ctx.words[idx as usize];
            let next = slot.get() + 1;
            slot.set(next);
            Ok(next)
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let run = instance.get_typed_func::<i32, i64>(&mut store, "run").expect("func");

    let mut ctx = TestCtx { words: &arena, calls: 0 };
    let result = store.enter(&mut ctx, |s| run.call(s, 3)).expect("call");
    assert_eq!(result, 42);
    assert_eq!(ctx.calls, 1);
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
        .func_wrap("env", "bounce", |mut call: HostCall<'_, '_, TestHost>, ctx: &mut TestCtx<'_>, idx: i32| {
            ctx.calls += 1;
            call.reenter(ctx, |caller| {
                let inner = caller.get_export("inner").and_then(|e| e.into_func()).ok_or_else(|| wasmtime::format_err!("missing inner"))?;
                let typed = inner.typed::<i32, i64>(&*caller)?;
                typed.call(caller, idx)
            })
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let outer = instance.get_typed_func::<i32, i64>(&mut store, "outer").expect("func");

    let mut ctx = TestCtx { words: &arena, calls: 0 };
    let result = store.enter(&mut ctx, |s| outer.call(s, 2)).expect("call");
    assert_eq!(result, 15);
    assert_eq!(ctx.calls, 1);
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
        .func_wrap("env", "ping", |_call: HostCall<'_, '_, TestHost>, ctx: &mut TestCtx<'_>| {
            ctx.calls += 1;
            Ok(())
        })
        .expect("wrap");
    let instance = linker.instantiate(&mut store, &module).expect("instantiate");
    let go = instance.get_typed_func::<(), ()>(&mut store, "go").expect("func");

    let err = go.call(&mut store, ()).expect_err("must trap outside enter");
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
    let inc_a = inst_a.get_typed_func::<(), i64>(&mut store_a, "inc0").expect("fn a");

    let mut linker_b = engine.linker::<TestHost>();
    linker_b.define_memory(&store_b, "env", "memory").expect("define b");
    let inst_b = linker_b.instantiate(&mut store_b, &module).expect("inst b");
    let inc_b = inst_b.get_typed_func::<(), i64>(&mut store_b, "inc0").expect("fn b");

    let mut ctx_a = TestCtx { words: &arena_a, calls: 0 };
    let mut ctx_b = TestCtx { words: &arena_b, calls: 0 };
    assert_eq!(store_a.enter(&mut ctx_a, |s| inc_a.call(s, ())).expect("a"), 11);
    assert_eq!(store_b.enter(&mut ctx_b, |s| inc_b.call(s, ())).expect("b"), 21);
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
    let load_at = instance.get_typed_func::<i32, i64>(&mut store, "load_at").expect("load_at");
    let store_at = instance.get_typed_func::<(i32, i64), ()>(&mut store, "store_at").expect("store_at");

    let mut ctx = TestCtx { words: region.words(), calls: 0 };
    assert_eq!(store.enter(&mut ctx, |s| load_at.call(s, 5 * 8)).expect("in-bounds load"), 100);
    store.enter(&mut ctx, |s| store_at.call(s, (5 * 8, 250))).expect("in-bounds store");
    assert_eq!(region.words()[5].get(), 250);

    // Reading at byte offset `PAGE_BYTES` hits the `PROT_NONE` guard page and must trap.
    let err = store.enter(&mut ctx, |s| load_at.call(s, PAGE_BYTES as i32)).expect_err("oob must trap");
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
        .func_wrap("env", "bump", |_call: HostCall<'_, '_, TestHost>, ctx: &mut TestCtx<'_>, idx: i32| {
            ctx.calls += 1;
            let slot = &ctx.words[idx as usize];
            slot.set(slot.get() + 1);
            Ok(slot.get() as i64)
        })
        .expect("wrap");

    let mut store = ArenaStore::<TestHost>::new(&engine, &arena).expect("store");
    linker.define_memory(&store, "env", "memory").expect("define memory");
    assert!(linker.instantiate(&mut store, &module).is_err(), "no context outside enter");
    assert_eq!(arena[3].get(), 0);

    let mut ctx = TestCtx { words: &arena, calls: 0 };
    store.enter(&mut ctx, |cx| linker.instantiate(cx, &module)).expect("instantiate inside enter");
    assert_eq!(ctx.calls, 1);
    assert_eq!(arena[3].get(), 1);
}
