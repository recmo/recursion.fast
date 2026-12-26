include!("tree_shared.rs");
// Keep the full row stride for the fold. Only the L0 query omits zero columns.
pub(super) fn leaf_bytes(i: usize) -> usize {
    if i == 0 {
        256 - placement::SUFFIX
    } else {
        256
    }
}

pub fn build(o: &dyn Oracle, i: usize, f: &[E]) -> Tree {
    build_width(o, i, f, leaf_bytes(i))
}

fn build_width(o: &dyn Oracle, i: usize, f: &[E], bytes_per_leaf: usize) -> Tree {
    assert!(bytes_per_leaf == 256 || (i == 0 && matches!(bytes_per_leaf, 176 | 192)));
    // CRT evaluation acts independently on each column. Check the coefficient
    // columns once, before producing any queries, instead of scanning 2 GiB.
    if bytes_per_leaf < 256 {
        assert!(f.chunks_exact(16).all(|row|
            row[bytes_per_leaf / 16..].iter().all(|x| *x == E::ZERO)));
    }
    let t = Instant::now();
    let n = N[i];
    let k = 1 << LEVELS[i].log_k;
    let (prep, pts) = prepare(o, i, f);
    // The full and ragged domains consist of aligned subtrees. In the
    // ragged case the shallow leaves occupy the end of the penultimate
    // level, adjacent to the parents of the deep leaves.
    fn parents(o: &dyn Oracle, i: usize, nodes: &mut [Digest], first: usize, count: usize) {
        let (before, after) = nodes.split_at_mut(2 * first);
        let tag = 0xf0 + (32 - width(i, first)) as u8;
        let id = ((i << 29) + first) as u32;
        oracle::batch_position_pairs(
            o,
            &mut before[first..first + count],
            &after[..2 * count],
            tag,
            id,
            width(i, 2 * first),
        );
    }

    fn row_data(rows: &[F64]) -> &[u8] {
        // F64 is repr(transparent) over u64. Match row_bytes exactly.
        #[cfg(not(target_endian = "little"))]
        compile_error!("terminal CRT requires little endian field elements");
        // SAFETY: immutable bytes of an initialized, padding-free slice.
        unsafe { std::slice::from_raw_parts(rows.as_ptr().cast(), std::mem::size_of_val(rows)) }
    }

    let mut nodes = vec![[0; 32]; 2 * n];
    let deep = 2 * n - (1 << LEVELS[i].height);
    let secure = o.wide_conns().is_some();
    let ranges = [0..deep, deep..n];
    let now = Instant::now();
    if secure {
        // The calling thread drives the CRT pool. A single independent
        // dispatcher overlaps the service pool with later CRT blocks.
        // Transfer owned buffers, never pointers into CRT worker scratch.
        let pool = std::sync::Mutex::new(Vec::<Vec<F64>>::new());
        let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, Vec<F64>)>(8);
        let target = &mut nodes;
        let recycle = &pool;
        std::thread::scope(|scope| {
            let hash = scope.spawn(move || {
                for (first, rows) in rx {
                    let bytes = row_data(&rows);
                    let count = rows.len() / 32;
                    oracle::batch(o, &mut target[first..first + count], &|j, buf| {
                        buf.extend_from_slice(&bytes[256 * j..256 * j + bytes_per_leaf]);
                        header(buf, i, first + j);
                    });
                    recycle.lock().unwrap().push(rows);
                    // Each tile is aligned to 8. Its bottom three levels
                    // depend only on this tile, even for the short leaves.
                    for shift in 1..=3 {
                        parents(o, i, target, first >> shift, count >> shift);
                    }
                }
            });
            for range in ranges {
                let tile = (8 * k).max(1 << 16);
                assert_eq!(range.len() % tile, 0);
                parallel::for_each(range.len() / tile, |j| {
                    let base = range.start + j * tile;
                    let first = leaf(i, base);
                    assert_eq!(first % tile, 0);
                    let get = || pool.lock().unwrap().pop().unwrap_or_default();
                    let mut rows = get();
                    // Emit each large L0 block as soon as the CRT has it.
                    // Combine small L1/L2 blocks to amortize service barriers.
                    let batch = tile.min(1 << 16);
                    rows.clear();
                    for offset in (0..tile).step_by(8 * k) {
                        prep.blocks8(&pts[base + offset..base + offset + 8 * k], |b, block| {
                            let end = offset + (b + 1) * k;
                            rows.extend_from_slice(block);
                            if end % batch == 0 {
                                assert_eq!(rows.len(), 32 * batch);
                                tx.send((first + end - batch, std::mem::take(&mut rows)))
                                    .unwrap();
                                if end < tile {
                                    rows = get();
                                    rows.clear();
                                }
                            }
                        });
                    }
                });
            }
            drop(tx);
            hash.join().unwrap();
        });
    } else {
        for range in ranges {
            if range.is_empty() {
                continue;
            }
            let first = leaf(i, range.start);
            let tag = 0xe0 + (32 - width(i, first)) as u8;
            assert_eq!(range.len() % (8 * k), 0);
            parallel::chunks_mut(&mut nodes[first..first + range.len()], 8 * k, |j, dst| {
                let base = range.start + j * 8 * k;
                prep.blocks8(&pts[base..base + 8 * k], |b, block| {
                    let id = ((i << 29) + first + j * 8 * k + b * k) as u32;
                    o.position_rows(
                        &mut dst[b * k..(b + 1) * k],
                        row_data(block),
                        256,
                        0,
                        bytes_per_leaf,
                        tag,
                        id,
                        None,
                        0,
                    );
                });
            });
        }
    }
    let leaves = now.elapsed();
    let upper = Instant::now();
    let limit = if secure { n >> 3 } else { n };
    for depth in (0..LEVELS[i].height).rev() {
        let start = 1 << depth;
        if start < limit {
            parents(o, i, &mut nodes, start, (limit - start).min(start));
        }
    }
    eprintln!(
        "L{i} domain+prepare {:?} CRT+leaves {leaves:?} upper nodes {:?}",
        now.duration_since(t),
        upper.elapsed()
    );
    Tree {
        nodes,
        coefficients: f.to_vec(),
        points: pts,
    }
}
pub fn choose(o: &dyn Oracle, i: usize, state: Digest) -> (u64, Vec<usize>, Digest) {
    let (nonce, h, asked) = fs6::transcript::least_nonce_t(o, &state, LEVELS[i].query_t);
    assert!(nonce < 1u64 << compact_wire::NONCES[[7, 14, 20][i]].1);
    let (pos, last) = positions(o, i, h);
    let size = path(i, &pos)
        .into_iter()
        .map(|u| width(i, u))
        .sum::<usize>();
    eprintln!("L{i} first nonce {nonce}, {asked} queries, {size} sibling bytes");
    (nonce, pos, last)
}
