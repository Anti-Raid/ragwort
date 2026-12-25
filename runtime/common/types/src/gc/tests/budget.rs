use super::*;

#[derive(ObjectGroup, Clone, Copy, PartialEq, Debug)]
enum Kind<'gc> {
    Pair(Gc<'gc, Pair>),
    Owner(Gc<'gc, Owner>),
    Bytes(Gc<'gc, Bytes>),
}

#[derive(Object)]
struct Pair { car: slot::Value, cdr: slot::Value }

#[derive(Object)]
struct Owner { text: slot::Host<String> }

#[derive(Object)]
struct Bytes { data: slot::Frozen<Box<[u8]>> }

fn pair<'gc>(mc: &Mutation<'gc>, car: Value<'gc>, cdr: Value<'gc>) -> Result<Value<'gc>, OutOfMemory> {
    Ok(Value::object(mc, Pair::new(mc, car, cdr)?))
}

/// Grows root 0's list until an allocation fails.
fn grow_until_full(arena: &mut Arena) -> Result<(), OutOfMemory> {
    arena.mutate_and_collect(|mc| {
        while let Ok(list) = pair(mc, Value::NULL, mc.root(0)) {
            mc.set_root(0, list);
        }
    })
}

#[test]
fn the_limit_fails_an_allocation_and_the_arena_recovers() {
    let mut arena = Arena::new(1 << 20, 1);
    // The list fills the heap, so a full collection makes no room.
    assert_eq!(grow_until_full(&mut arena), Err(OutOfMemory));
    assert!(arena.peak() <= arena.limit(), "peak {} over {}", arena.peak(), arena.limit());
    assert!(arena.committed_bytes() <= 1 << 20);
    // The work done before the failure is kept: the list is still there.
    let len = arena.mutate(|mc| {
        let mut n = 0;
        let mut v = mc.root(0);
        while let Some(p) = v.downcast::<Pair>(mc) {
            n += 1;
            v = p.cdr(mc);
        }
        n
    });
    assert!(len > 10_000, "{len}");
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    arena.collect();
    for _ in 0..100 {
        arena.mutate_and_collect(|mc| (0..1000).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop))).unwrap().unwrap();
    }
}

/// A heap full of garbage does not fail an allocation. The reserve covers it, and the full collection
/// that the reserve makes due runs after the mutation.
#[test]
fn the_reserve_lets_a_mutation_finish_and_collects() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        while !mc.collection_due() {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
    });
    let (majors, _) = arena.collections();
    arena.mutate_and_collect(|mc| {
        assert!(mc.collection_due());
        pair(mc, Value::NULL, Value::NULL).unwrap();
    })
    .unwrap();
    assert_eq!(arena.collections().0, majors + 1);
    arena.mutate(|mc| assert!(!mc.collection_due()));
}

#[test]
fn optional_allocations_neither_record_a_failure_nor_use_the_reserve() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.set_reserve(1 << 20);
    arena
        .mutate_and_collect(|mc| {
            assert_eq!(mc.optional(|| pair(mc, Value::NULL, Value::NULL)).map(drop), Err(OutOfMemory));
            assert!(!mc.collection_due());
            pair(mc, Value::NULL, Value::NULL).unwrap();
            assert!(mc.collection_due());
        })
        .unwrap();
}

#[test]
fn charges_count_until_dropped() {
    let mut arena = Arena::new(1 << 20, 1);
    let used = arena.used();
    arena.mutate(|mc| {
        let mut charge = mc.charge();
        charge.grow(1000).unwrap();
        assert_eq!(mc.used(), used + 1000);
        charge.shrink(400);
        assert_eq!(mc.used(), used + 600);
        assert_eq!(charge.grow(2 << 20), Err(OutOfMemory));
        assert_eq!(charge.bytes(), 600);
    });
    assert_eq!(arena.used(), used);
    // A failed charge is recorded, as a failed allocation is.
    let result = arena.mutate_and_collect(|mc| mc.charge().grow(2 << 20));
    assert_eq!(result, Err(OutOfMemory));
    // The heap has room, but never enough for that charge. Its retry fails again.
    let result = arena.mutate_and_collect(|mc| mc.charge().grow(2 << 20));
    assert_eq!(result, Err(OutOfMemory));
    // The collection clears the failure.
    arena.mutate_and_collect(|mc| mc.charge().grow(100).map(drop)).unwrap().unwrap();
    let result = arena.mutate_and_collect(|mc| mc.charge().grow(2 << 20));
    assert_eq!(result, Err(OutOfMemory));
}

#[test]
fn hosts_are_charged_until_freed() {
    let mut arena = Arena::new(1 << 20, 1);
    // Allocate one host value first, so that the tables are already sized when `used` is read.
    arena.mutate(|mc| {
        mc.host(0u64).unwrap();
    });
    arena.collect();
    let used = arena.used();
    arena.mutate(|mc| {
        mc.host([0u8; 1000]).unwrap();
    });
    assert_eq!(arena.used(), used + 1000 + HOST_COST);
    arena.collect();
    assert_eq!(arena.used(), used);
}

/// The bytes that a host value owns outside the arena are charged until the value is freed, at the count that was last
/// set.
#[test]
fn hosts_count_the_bytes_they_own() {
    let mut arena = Arena::new(1 << 20, 1);
    arena.mutate(|mc| {
        mc.host(0u64).unwrap();
    });
    arena.collect();
    let used = arena.used();
    let base = size_of::<String>() + HOST_COST;
    arena.mutate(|mc| {
        let text = mc.host(String::from("hi")).unwrap();
        text.set_owned_bytes(mc, 1000).unwrap();
        assert_eq!(mc.used(), used + base + 1000);
        text.erase().set_owned_bytes(mc, 300).unwrap();
        assert_eq!(mc.used(), used + base + 300);
        let held = text.get(mc).unwrap();
        assert_eq!(text.set_owned_bytes(mc, 0), Err(HostError::InUse));
        drop(held);
        assert_eq!(text.set_owned_bytes(mc, 2 << 20), Err(HostError::OutOfMemory));
        assert_eq!(mc.used(), used + base + 300, "a failed claim counts nothing");
    });
    // No object holds the value, so a collection frees it and refunds its whole charge.
    assert_eq!(arena.used(), used + base + 300);
    arena.collect();
    assert_eq!(arena.used(), used);
}

#[test]
fn freed_hosts_ignore_owned_bytes() {
    let mut arena = Arena::new(1 << 20, 1);
    let stale = arena.mutate(|mc| mc.host(String::new()).unwrap().to_word());
    arena.collect();
    let used = arena.used();
    arena.mutate(|mc| {
        let fresh = mc.host(String::new()).unwrap();
        assert_eq!(fresh.to_word() & 0xffff_ffff, stale & 0xffff_ffff, "the slot should be reused");
        let used = mc.used();
        let stale = HostRef::<String> { id: fresh.id, generation: fresh.generation - 1, _marker: PhantomData };
        stale.set_owned_bytes(mc, 5000).unwrap();
        assert_eq!(mc.used(), used);
    });
    arena.collect();
    assert_eq!(arena.used(), used);
}

#[test]
fn injected_failures_fail_the_picked_allocation() {
    let mut arena = Arena::new(4 << 20, 1);
    arena.fail_after(Some(5));
    let made = arena.mutate(|mc| (0..10).take_while(|_| pair(mc, Value::NULL, Value::NULL).is_ok()).count());
    assert_eq!(made, 5);
    // The failure is injected only once, and the next allocations continue in the same hole.
    let pages = arena.pages_bytes();
    arena.mutate(|mc| {
        for _ in 0..10 {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
    });
    assert_eq!(arena.pages_bytes(), pages);
    // An allocation that fails and is retried many times does not waste memory.
    for _ in 0..2000 {
        arena.fail_after(Some(50));
        let result = arena.mutate_and_collect(|mc| (0..100).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop)));
        assert_eq!(result, Err(OutOfMemory));
    }
    assert!(arena.pages_bytes() <= 1 << 20, "{} bytes of pages", arena.pages_bytes());
    arena.fail_after(None);
    arena.mutate_and_collect(|mc| (0..1000).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop))).unwrap().unwrap();
}

/// A minor collection sweeps only the pages allocated into since the last collection, even with an old heap that is many
/// times bigger. The allocator reuses the memory that the minor collection frees. A new object that an old page refers to
/// stays alive through the old page's dirty cards.
#[test]
fn minor_collections_sweep_only_young_pages() {
    let mut arena = Arena::new(64 << 20, 1);
    arena.mutate(|mc| {
        for _ in 0..300_000 {
            let list = pair(mc, Value::NULL, mc.root(0)).unwrap();
            mc.set_root(0, list);
        }
    });
    arena.collect();
    let (old, pages) = (arena.meta.used.get(), arena.pages_bytes());
    for round in 0..50 {
        arena.mutate(|mc| {
            for _ in 0..20_000 {
                pair(mc, Value::NULL, Value::NULL).unwrap();
            }
            // Store a new object in the head of the old list.
            let head = mc.root(0).downcast::<Pair>(mc).unwrap();
            head.set_car(mc, pair(mc, Value::fixnum(round).unwrap(), Value::NULL).unwrap());
        });
        let young = arena.meta.young_pages.iter(false).count();
        assert!(young * 10 < old, "{young} young pages of {old}");
        arena.collect_minor();
        assert_eq!(arena.meta.young_pages.iter(false).count(), 0);
    }
    assert!(arena.pages_bytes() <= pages + (1 << 20), "{} bytes of pages, from {pages}", arena.pages_bytes());
    let (len, last) = arena.mutate(|mc| {
        let head = mc.root(0).downcast::<Pair>(mc).unwrap();
        let last = head.car(mc).downcast::<Pair>(mc).unwrap().car(mc).as_fixnum();
        let (mut n, mut v) = (0, mc.root(0));
        while let Some(p) = v.downcast::<Pair>(mc) {
            n += 1;
            v = p.cdr(mc);
        }
        (n, last)
    });
    assert_eq!((len, last), (300_000, Some(49)));
}

/// A minor collection releases the pages that a burst of garbage left free, except for one nursery's worth.
#[test]
fn a_minor_collection_gives_back_what_a_burst_freed() {
    let mut arena = Arena::new(64 << 20, 1);
    arena.mutate(|mc| {
        for _ in 0..1_000_000 {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
        // Keep an object on the last page. The free pages before it are then released, not trimmed from the count of pages handed out.
        let last = pair(mc, Value::NULL, Value::NULL).unwrap();
        mc.set_root(0, last);
    });
    assert!(arena.committed_bytes() > 20 << 20, "{}", arena.committed_bytes());
    arena.collect_minor();
    assert_eq!(arena.collections(), (0, 1));
    assert!(arena.committed_bytes() <= arena.meta.nursery.get() + (1 << 20), "{} bytes committed", arena.committed_bytes());
}

/// Freed pages are refunded, and are charged again once they are reused.
#[test]
fn released_pages_are_refunded() {
    let mut arena = Arena::new(64 << 20, 1);
    arena.mutate(|mc| {
        for _ in 0..1_000_000 {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
        // Keep an object on the last page. The free pages before it are then released, not trimmed from the count of pages handed out.
        let last = pair(mc, Value::NULL, Value::NULL).unwrap();
        mc.set_root(0, last);
    });
    let peak = arena.used();
    assert!(peak > 20 << 20, "{peak}");
    arena.collect();
    let pages = arena.committed_bytes() / (PAGE * 8);
    assert!(arena.used() >= pages * PAGE_COST);
    assert!(arena.pages_bytes() > 20 << 20, "the pages were trimmed");
    assert!(arena.used() < peak / 4, "{} of {peak}", arena.used());
    arena.mutate(|mc| {
        for _ in 0..1_000_000 {
            pair(mc, Value::NULL, Value::NULL).unwrap();
        }
    });
    assert!(arena.used() >= peak - (1 << 20), "{} of {peak}", arena.used());
    assert_eq!(arena.peak(), peak.max(arena.used()));
}

/// Returns an arena with about a megabyte of live pairs in root 1. So the occupied pages alone start a major cycle only
/// beyond a couple of megabytes.
fn arena_with_live_pages(limit: usize) -> Arena {
    let mut arena = Arena::new(limit, 2);
    arena.mutate(|mc| {
        for _ in 0..40_000 {
            mc.set_root(1, pair(mc, Value::NULL, mc.root(1)).unwrap());
        }
    });
    arena.collect();
    arena
}

/// Host values and old frozen values count toward the start of a major cycle, as pages do. So the dead ones
/// are freed long before the arena nears its limit.
#[test]
fn dead_hosts_and_frozen_values_pace_major_cycles() {
    let limit = 32 << 20;
    let mut arena = arena_with_live_pages(limit);
    for _ in 0..2000 {
        arena
            .mutate_and_collect(|mc| {
                for _ in 0..100 {
                    let text = mc.host(String::new()).unwrap();
                    text.set_owned_bytes(mc, 200).unwrap();
                    Owner::new(mc, Some(text)).unwrap();
                }
            })
            .unwrap();
    }
    assert!(arena.collections().0 > 0);
    assert!(arena.peak() < limit / 2, "hosts: peak {} of {limit}", arena.peak());

    let mut arena = arena_with_live_pages(limit);
    for _ in 0..3000 {
        // Each value stays alive past the end of its mutation, so a minor collection can make it old before it dies.
        arena
            .mutate_and_collect(|mc| {
                let bytes = Bytes::new(mc, mc.frozen_owning(Box::from([0u8; 10_000]), 10_000).unwrap()).unwrap();
                mc.set_root(0, Value::object(mc, bytes));
            })
            .unwrap();
        arena.collect_minor();
    }
    assert!(arena.collections().0 > 0);
    assert!(arena.peak() < limit / 2, "frozen values: peak {} of {limit}", arena.peak());
}

/// With most of the limit live, major cycles still start early enough to finish in slices between the
/// mutations. So the reserve never forces a full collection, which would be one pause as long as a whole cycle.
#[test]
fn a_nearly_full_heap_is_collected_in_slices() {
    let limit = 8 << 20;
    let mut arena = Arena::new(limit, 1);
    arena.mutate(|mc| mc.set_root(0, Value::object(mc, GcVec::<slot::Value>::new(mc).unwrap().head())));
    let live = 2500;
    for i in 0..20_000usize {
        arena
            .mutate_and_collect(|mc| {
                let table = GcVec::<slot::Value>::of(mc.root(0).downcast(mc).unwrap());
                let entry = Value::object(mc, Bytes::new(mc, mc.frozen_owning(Box::from([0u8; 2000]), 2000).unwrap()).unwrap());
                let entry = pair(mc, entry, Value::NULL).unwrap();
                for _ in 0..4 {
                    pair(mc, entry, Value::NULL).unwrap();
                }
                if table.len(mc) < live {
                    table.push(mc, entry).unwrap();
                } else {
                    table.set(mc, i * 7919 % live, entry);
                }
            })
            .unwrap();
    }
    assert!(arena.collections().0 > 5, "{:?}", arena.collections());
    assert!(arena.peak() <= limit - limit / 16, "peak {} of {limit}: the reserve was drawn on", arena.peak());
}

/// Frozen values count toward the start of a minor collection, as objects do. So short-lived frozen values held by small
/// objects are freed long before the arena nears its limit.
#[test]
fn young_frozen_values_pace_minor_collections() {
    let limit = 32 << 20;
    let mut arena = Arena::new(limit, 1);
    for _ in 0..2000 {
        arena
            .mutate_and_collect(|mc| {
                for _ in 0..20 {
                    Bytes::new(mc, mc.frozen_owning(Box::from([0u8; 4000]), 4000).unwrap()).unwrap();
                }
            })
            .unwrap();
    }
    assert!(arena.collections().1 > 0);
    assert!(arena.peak() < limit / 4, "peak {} of {limit}", arena.peak());
}

/// Once host values die, the host table removes the free slots at its end and shrinks its capacity.
/// New values take the lowest free ids.
#[test]
fn host_tables_shrink_after_their_values_die() {
    let mut arena = Arena::new(64 << 20, 1);
    fn tables(arena: &Arena) -> (usize, usize) {
        (arena.meta.hosts.borrow().capacity(), arena.meta.free_hosts.borrow().capacity())
    }
    arena.mutate(|mc| {
        for i in 0..100_000 {
            let owner = Owner::new(mc, Some(mc.host(String::new()).unwrap())).unwrap();
            if i == 500 {
                mc.set_root(0, Value::object(mc, owner));
            }
        }
    });
    arena.collect();
    assert_eq!(arena.hosts(), 501, "the live value at 500 keeps the slots before it");
    assert!(tables(&arena).0 < 2000 && tables(&arena).1 < 2000, "{:?}", tables(&arena));
    arena.mutate(|mc| assert_eq!(mc.host(0u8).unwrap().id, 0, "the lowest free id first"));
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    arena.collect();
    assert_eq!(arena.hosts(), 0);
    assert!(tables(&arena).0 <= 64 && tables(&arena).1 <= 64, "{:?}", tables(&arena));
}

/// A slot that is removed from the table and later created again starts at a generation past the ones it had. So a stale
/// reference to the slot reads nothing.
#[test]
fn dropped_host_slots_never_reuse_a_generation() {
    let mut arena = Arena::new(1 << 20, 1);
    let stale = arena.mutate(|mc| {
        let host = mc.host(String::from("old")).unwrap();
        (host.id, host.generation)
    });
    arena.collect();
    assert_eq!(arena.hosts(), 0);
    arena.mutate(|mc| {
        let fresh = mc.host(String::from("new")).unwrap();
        assert_eq!(fresh.id, stale.0);
        assert!(fresh.generation > stale.1);
        let stale = HostRef::<String> { id: stale.0, generation: stale.1, _marker: PhantomData };
        assert!(stale.get(mc).is_none());
    });
}

/// The host table is charged as it grows, so growing it cannot take the arena past its limit.
/// The limits tried here cover both cases: the table's last growth fits under the limit, and it does not fit.
#[test]
fn host_tables_grow_within_the_limit() {
    for limit in (512..1024).step_by(32).map(|k| k << 10) {
        let arena = Arena::new(limit, 1);
        let made = arena.mutate(|mc| (0..).take_while(|_| mc.host(()).is_ok()).count());
        assert!(made > 1000);
        assert!(arena.peak() <= limit, "peak {} of {limit}", arena.peak());
    }
}

#[test]
fn collecting_when_due_keeps_collection_incremental() {
    let limit = 4 << 20;
    let mut arena = Arena::new(limit, 1);
    // Build a live list, so that cycles have something to mark. The loop below allocates garbage in mutations that end as soon as `should_collect` is true.
    arena.mutate(|mc| {
        for _ in 0..10_000 {
            let list = pair(mc, Value::NULL, mc.root(0)).unwrap();
            mc.set_root(0, list);
        }
    });
    arena.maybe_collect().unwrap();
    let (mut made, mut longest) = (0, 0);
    while made < 40 * limit {
        let n = arena
            .mutate_and_collect(|mc| {
                assert!(!mc.should_collect() || mc.collection_due());
                let mut n = 0;
                while !mc.should_collect() {
                    pair(mc, Value::NULL, Value::NULL).unwrap();
                    n += 1;
                }
                n
            })
            .unwrap();
        made += n * 24;
        longest = longest.max(n * 24);
    }
    let (majors, minors) = arena.collections();
    assert!(majors > 0 && minors > 0, "{majors} majors, {minors} minors");
    // The peak never reaches the reserve, so no full collection ran. No mutation allocated more than one nursery.
    assert!(arena.peak() <= limit - limit / 16, "peak {} of {limit}", arena.peak());
    assert!(longest <= (limit / 8).clamp(64 << 10, 4 << 20) + 64, "{longest}");
    let len = arena.mutate(|mc| {
        let (mut n, mut v) = (0, mc.root(0));
        while let Some(p) = v.downcast::<Pair>(mc) {
            (n, v) = (n + 1, p.cdr(mc));
        }
        n
    });
    assert_eq!(len, 10_000);
}

#[test]
fn the_arena_is_starved_once_live_data_leaves_a_full_collection_too_little_room() {
    let limit = 4 << 20;
    let mut arena = Arena::new(limit, 1);
    // Every mutation keeps what it allocates. Once the live list nearly fills the heap, a forced full collection frees nothing, and
    // the arena is starved instead of starting another such collection a few allocations later.
    let mut rounds = 0;
    let failed = loop {
        rounds += 1;
        let round = arena.mutate_and_collect(|mc| {
            while !mc.should_collect() {
                let list = pair(mc, Value::NULL, mc.root(0)).unwrap();
                mc.set_root(0, list);
            }
        });
        if round.is_err() || rounds > 100_000 {
            break round.is_err();
        }
    };
    assert!(failed, "{rounds} rounds, {:?} collections", arena.collections());
    // The heap was nearly full by then, and few full collections ran before it.
    assert!(arena.live_bytes() > limit / 2, "{} live of {limit}", arena.live_bytes());
    assert!(arena.collections().0 < 100, "{:?} collections", arena.collections());
    // Each further call fails too, until the host drops the list.
    assert_eq!(arena.maybe_collect(), Err(OutOfMemory));
    assert!(arena.should_collect());
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    assert_eq!(arena.mutate_and_collect(|mc| pair(mc, Value::NULL, Value::NULL).map(drop)), Ok(Ok(())));
}

#[test]
fn a_heap_three_quarters_full_of_live_data_keeps_running() {
    let limit = 4 << 20;
    let mut arena = Arena::new(limit, 1);
    // About three quarters of the room past the reserve is a live list. The mutations below make garbage only.
    arena.mutate(|mc| {
        for _ in 0..(limit - limit / 16) * 3 / 4 / 24 {
            let list = pair(mc, Value::NULL, mc.root(0)).unwrap();
            mc.set_root(0, list);
        }
    });
    let mut made = 0;
    while made < 8 * limit {
        let n = arena
            .mutate_and_collect(|mc| {
                let mut n = 0;
                while !mc.should_collect() {
                    pair(mc, Value::NULL, Value::NULL).unwrap();
                    n += 1;
                }
                n
            })
            .unwrap();
        made += n * 24 + 24;
    }
    assert!(arena.collections().0 > 1, "{:?} collections", arena.collections());
}

/// One pair in six survives, so a survivor sits in almost every line and no line becomes free. Evacuation chooses pages by
/// the words of their live objects, not by their lines in use, so the survivors are packed and the arena does not fill up.
#[test]
fn scattered_survivors_are_packed() {
    let mut arena = Arena::new(8 << 20, 1);
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    for _ in 0..200 {
        arena
            .mutate_and_collect(|mc| {
                let mut kept = mc.root(0);
                for index in 0..3000 {
                    if index % 6 == 0 {
                        kept = pair(mc, Value::fixnum(index).unwrap(), kept).unwrap();
                    } else {
                        pair(mc, Value::fixnum(index).unwrap(), Value::NULL).unwrap();
                    }
                }
                mc.set_root(0, kept);
            })
            .unwrap();
    }
    // 100,000 pairs of 24 bytes are kept. With a survivor in every line they would hold about 13 MB of lines.
    arena.collect();
    assert!(arena.occupied_bytes() < 6 << 20, "{} bytes occupied", arena.occupied_bytes());
}

/// The arena writes only the words and records of pages it handed out. So memory that a later region reuses from a dropped
/// one is zeroed only below the highest page handed out.
#[test]
fn nothing_past_the_high_water_page_is_written() {
    let mut arena = Arena::new(8 << 20, 1);
    arena.mutate(|mc| mc.set_root(0, Value::object(mc, GcVec::<slot::Value>::new(mc).unwrap().head())));
    for round in 0..40 {
        arena
            .mutate_and_collect(|mc| {
                let table = GcVec::<slot::Value>::of(mc.root(0).downcast(mc).unwrap());
                for index in 0..500 {
                    let entry = pair(mc, Value::fixnum(index).unwrap(), Value::NULL).unwrap();
                    if index % 5 == 0 {
                        table.push(mc, entry).unwrap();
                    }
                }
            })
            .unwrap();
        if round % 10 == 9 {
            arena.set_evacuate_all(true);
            arena.collect();
            arena.set_evacuate_all(false);
        }
    }
    arena.trim();
    let high = arena.meta.high_water.get();
    assert!(high > 1);
    assert!(arena.memory.words()[high * PAGE..].iter().all(|word| word.get() == 0), "a word past page {high} was written");
    assert!(arena.records.words()[high * PAGE_WORDS..].iter().all(|word| word.get() == 0), "a record past page {high} was written");
}

#[test]
fn an_allowance_counts_down_and_gives_back_the_one_it_replaced() {
    let arena = Arena::new(4 << 20, 1);
    arena.mutate(|mc| {
        let outer = mc.begin_work(100);
        assert_eq!(mc.spend_work(30), Ok(()));
        assert_eq!(mc.work_left(), 70);
        let inner = mc.begin_work(10);
        assert_eq!(mc.spend_work(11), Err(OutOfWork));
        assert_eq!(mc.work_left(), 0);
        assert_eq!(mc.end_work(inner), 10);
        assert_eq!(mc.work_left(), 70);
        assert_eq!(mc.end_work(outer), 30);
        assert_eq!(mc.work_left(), u64::MAX);
    });
}

#[test]
fn the_work_left_stays_at_one_address_when_the_arena_moves() {
    let arena = Arena::new(4 << 20, 1);
    let address = arena.work_addr();
    let moved = Box::new(arena);
    assert_eq!(moved.work_addr(), address);
}

#[test]
fn the_allowance_counts_the_allocations_of_every_mutation() {
    let mut arena = Arena::new(1 << 22, 1);
    let mut calls = 0;
    // Each call allocates one pair, far below the allowance, so only all of them together use it up.
    while !arena.mutate(|mc| pair(mc, Value::NULL, Value::NULL).is_ok() && mc.should_collect()) {
        calls += 1;
        assert!(calls < 1 << 20, "no collection became due");
    }
    assert!(calls > 1);
    arena.maybe_collect().expect("room");
    // The collection gives a new allowance.
    assert!(!arena.mutate(|mc| mc.should_collect()));
}

/// The pace of a major cycle follows what is allocated. Bytes that one call counted do not count again in the next.
#[test]
fn each_allocated_byte_is_paced_once() {
    let mut arena = Arena::new(4 << 20, 1);
    arena.mutate(|mc| {
        for _ in 0..10_000 {
            let list = pair(mc, Value::NULL, mc.root(0)).unwrap();
            mc.set_root(0, list);
        }
    });
    arena.collect();
    arena.collect_slice(1);
    arena.maybe_collect().unwrap();
    arena.mutate(|mc| (0..100).try_for_each(|_| pair(mc, Value::NULL, Value::NULL).map(drop))).unwrap();
    let before = arena.meta.debt.get();
    arena.maybe_collect().unwrap();
    let debt = arena.meta.debt.get();
    assert_eq!(arena.phase(), Phase::Marking);
    assert!(debt > before, "the pairs were not counted");
    arena.maybe_collect().unwrap();
    assert_eq!(arena.meta.debt.get(), debt);
}

#[test]
fn pacing_that_moves_nothing_renews_the_allowance() {
    let mut arena = Arena::new(1 << 22, 1);
    let mut allocated = 0u64;
    let mut paces = 0u64;
    while allocated < 200_000 {
        let due = arena.mutate(|mc| {
            pair(mc, Value::NULL, Value::NULL).expect("room");
            mc.should_collect()
        });
        allocated += 1;
        if due {
            assert!(arena.mutate(|mc| mc.maybe_collect_nonmoving()));
            paces += 1;
        }
    }
    // Without a new allowance, a collection stays due after the first pace, and each allocation asks for another.
    assert!(paces > 0);
    assert!(paces < allocated / 100, "{paces} paces");
    arena.maybe_collect().expect("room");
}

/// Pushes pairs on the list in root 0, pacing whenever a collection is due and moving nothing, until an allocation fails or
/// `most` pairs were made. Returns how many were made.
fn push_paced(arena: &mut Arena, most: u64) -> u64 {
    for made in 0..most {
        let due = arena.mutate(|mc| {
            let list = pair(mc, Value::NULL, mc.root(0)).ok()?;
            mc.set_root(0, list);
            Some(mc.should_collect())
        });
        let Some(due) = due else { return made };
        if due {
            assert!(arena.mutate(|mc| mc.maybe_collect_nonmoving()));
        }
    }
    most
}

/// Live data that fills the arena while nothing may move takes a bounded number of collections, whatever the limit. Otherwise a
/// script that fills its memory costs the square of the limit in time.
#[test]
fn filling_the_arena_without_moves_takes_few_collections() {
    for limit in [4 << 20, 12 << 20, 48 << 20] {
        let mut arena = Arena::new(limit, 1);
        arena.mutate(|mc| mc.set_root(0, Value::NULL));
        push_paced(&mut arena, u64::MAX);
        assert!(arena.peak() > limit - limit / 32, "only {} of {limit} was used", arena.peak());
        let (majors, minors) = arena.collections();
        assert!(majors < 40 && minors < 200, "{majors} major and {minors} minor collections for {limit} bytes");
    }
}

/// Live data that nearly fills the arena and is then dropped, while nothing may move, is collected before the arena runs out.
#[test]
fn live_data_dropped_near_the_limit_is_collected_without_moves() {
    let limit = 12 << 20;
    let mut arena = Arena::new(limit, 1);
    arena.mutate(|mc| mc.set_root(0, Value::NULL));
    let mut pairs = 0;
    while !arena.meta.short.get() {
        assert_eq!(push_paced(&mut arena, 1000), 1000, "the arena filled up before a collection left it short");
        pairs += 1000;
    }
    for _ in 0..8 {
        arena.mutate(|mc| mc.set_root(0, Value::NULL));
        assert_eq!(push_paced(&mut arena, pairs / 2), pairs / 2);
    }
    arena.maybe_collect().expect("room");
}

/// A large object takes the pages that a collection inside a mutation freed, also when they join the pages never used. Wasm memory
/// never shrinks, so it should not grow for that object.
#[test]
fn a_large_object_reuses_the_last_pages_that_a_collection_without_moves_freed() {
    let arena = Arena::new(16 << 20, 1);
    let small = arena.mutate(|mc| {
        for _ in 0..100_000 {
            Pair::new(mc, Value::NULL, Value::NULL).expect("room for a pair");
        }
        assert!(mc.collect_nonmoving());
        mc.heap.m.high_water.get()
    });
    // Twice the pages of the pairs, so they fit only together with new ones.
    let bytes = 2 * small * PAGE * 8;
    arena.mutate(|mc| crate::bytevector::Bytevectors::new(mc).from_slice(&vec![1; bytes]).map(|_| ()).expect("room for the bytes"));
    let high = arena.meta.high_water.get();
    assert!(high < small * 5 / 2, "{high} pages used, {small} before");
}

#[test]
fn only_a_mutation_that_is_not_nested_collects_and_kept_values_stay() {
    let mut arena = Arena::new(1 << 22, 1);
    assert!(!arena.mutate(|_| arena.mutate(|mc| mc.collect_nonmoving())), "a nested mutation does not collect");
    let car = arena.mutate(|mc| {
        let mut garbage = Value::NULL;
        for index in 0..10_000 {
            garbage = pair(mc, Value::fixnum(index).expect("a small number"), garbage).expect("room for garbage");
        }
        let kept = mc.keep(pair(mc, Value::fixnum(7).expect("a small number"), Value::NULL).expect("room")).expect("a root");
        let before = mc.nonmoving_collections();
        assert!(mc.collect_nonmoving());
        assert_eq!(mc.nonmoving_collections(), before + 1);
        // New pairs reuse the garbage's memory but not the kept pair's.
        for _ in 0..10_000 {
            pair(mc, Value::NULL, Value::NULL).expect("room after the collection");
        }
        kept.get().downcast::<Pair>(mc).expect("still a pair").car(mc).as_fixnum()
    });
    assert_eq!(car, Some(7));
    arena.maybe_collect().expect("room");
}
