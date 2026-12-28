include!("tree_shared.rs");
// Keep the full row stride for the fold. Only the L0 query omits zero columns.
pub(super) fn leaf_bytes(i: usize) -> usize {
    if i == 0 {
        ROW - SUFFIX
    } else {
        ROW
    }
}

pub fn build(o: &dyn Oracle, i: usize, f: &[E]) -> Tree {
    build_width(o, i, f, leaf_bytes(i))
}

fn build_width(o: &dyn Oracle, i: usize, f: &[E], bytes_per_leaf: usize) -> Tree {
    assert!(bytes_per_leaf == ROW || (i == 0 && matches!(bytes_per_leaf, 176 | 192 | 224)));
    // CRT evaluation acts independently on each column. Check the coefficient
    // columns once, before producing any queries, instead of scanning 2 GiB.
    if bytes_per_leaf < ROW {
        assert!(f.chunks_exact(16).all(|row|
            row[bytes_per_leaf / 16..].iter().all(|x| *x == E::ZERO)));
    }
    let t = Instant::now();
    let n = N[i];
    let k = 1 << LEVELS[i].log_k;
    let secure = o.wide_conns().is_some();
    let (prep, mut pts) = if secure {
        (prepare_columns(i, f), vec![F64::ZERO; n])
    } else {
        prepare(o, i, f)
    };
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
    let ranges = [0..deep, deep..n];
    let now = Instant::now();
    if secure {
        // A service worker owns a complete batch of leaves and its first
        // three parent levels. All four ranges are disjoint, even in a
        // ragged tree: level j covers [n >> j, 2*n >> j). Splitting once
        // avoids a barrier across all sockets at each level of each batch.
        use std::sync::Mutex;
        let batch = k.max(1 << 14);
        assert_eq!(n % batch, 0);
        let (upper, leaves) = nodes.split_at_mut(n);
        let (upper, pairs) = upper.split_at_mut(n >> 1);
        let (upper, fours) = upper.split_at_mut(n >> 2);
        let (_, eights) = upper.split_at_mut(n >> 3);
        let outputs: Vec<_> = leaves.chunks_exact_mut(batch)
            .zip(pairs.chunks_exact_mut(batch >> 1))
            .zip(fours.chunks_exact_mut(batch >> 2))
            .zip(eights.chunks_exact_mut(batch >> 3))
            .map(|(((a, b), c), d)| Some([a, b, c, d]))
            .collect();
        let pool = Mutex::new(Vec::<Vec<F64>>::new());
        let (tx, rx) = std::sync::mpsc::sync_channel::<(usize, Vec<F64>)>(8);
        let recycle = &pool;
        std::thread::scope(|scope| {
            let hash = scope.spawn(move || {
                let jobs = Mutex::new((rx, outputs));
                let consume = |_| loop {
                    let (first, rows, layers) = {
                        let mut jobs = jobs.lock().unwrap();
                        let Ok((first, rows)) = jobs.0.recv() else { break };
                        let layers = jobs.1[(first - n) / batch].take().unwrap();
                        (first, rows, layers)
                    };
                    let bytes = row_data(&rows);
                    let [leaves, pairs, fours, eights] = layers;
                    o.ask_many_here(leaves, &|j, buf| {
                        buf.extend_from_slice(&bytes[ROW * j..ROW * j + bytes_per_leaf]);
                        header(buf, i, first + j);
                    });
                    recycle.lock().unwrap().push(rows);
                    // Use the reader's pair encoder, including child trimming.
                    // ask_many_here stays on this worker and its connection.
                    let mut children = leaves;
                    for (shift, parents) in [pairs, fours, eights].into_iter().enumerate() {
                        let start = first >> (shift + 1);
                        o.ask_many_here(parents, &|j, buf| {
                            pair(buf, i, start + j, &children[2 * j], &children[2 * j + 1]);
                        });
                        children = parents;
                    }
                };
                if !o.run_wide(o.wide_conns().unwrap(), &consume) {
                    consume(0);
                }
            });
            for range in ranges {
                let tile = (8 * k).max(1 << 16);
                assert_eq!(range.len() % tile, 0);
                parallel::chunks_mut(&mut pts[range.clone()], tile, |j, points| {
                    let base = range.start + j * tile;
                    // The absolute query index fixes each point. Fill only
                    // this tile so the first CRT needn't wait for all N[i].
                    domain::fill(o, i, base, points).unwrap();
                    let first = leaf(i, base);
                    assert_eq!(first % tile, 0);
                    let get = || pool.lock().unwrap().pop().unwrap_or_default();
                    let mut rows = get();
                    // Emit each large L0 block as soon as the CRT has it.
                    // Combine small L1/L2 blocks into aligned batches.
                    rows.clear();
                    for offset in (0..tile).step_by(8 * k) {
                        prep.blocks8(&points[offset..offset + 8 * k], |b, block| {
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
                        ROW,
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
    assert!(nonce < 1u64 << QUERY_BITS[i]);
    let (pos, last) = positions(o, i, h);
    let size = path(i, &pos)
        .into_iter()
        .map(|u| width(i, u))
        .sum::<usize>();
    eprintln!("L{i} first nonce {nonce}, {asked} queries, {size} sibling bytes");
    (nonce, pos, last)
}
