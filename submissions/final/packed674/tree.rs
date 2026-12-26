include!("tree_shared.rs");
fn leaf_bytes(_: usize) -> usize { 256 }
pub fn build(o: &dyn Oracle, i: usize, f: &[E]) -> Tree {
    let t = Instant::now();
    let n = N[i];
    let k = 1 << LEVELS[i].log_k;
    let (prep, pts) = prepare(o, i, f);
    // Keep eight workers busy at k=32768, with at most 512 MiB of row buffers.
    // The shallow and deep ranges are individually contiguous in heap order.
    let mut nodes = vec![[0; 32]; 2 * n];
    let deep = 2 * n - (1 << LEVELS[i].height);
    let mut rows = vec![F64::ZERO; n.min(1 << 21) * 32];
    let mut enc = t.elapsed();
    let mut hashing = std::time::Duration::ZERO;
    for range in [0..deep, deep..n] {
        for start in range.clone().step_by(1 << 21) {
            let count = (range.end - start).min(1 << 21);
            let dst = &mut rows[..count * 32];
            let now = Instant::now();
            parallel::chunks_mut(dst, 8 * k * 32, |j, tile| {
                let base = start + j * 8 * k;
                let points = &pts[base..base + tile.len() / 32];
                if points.len() == 8 * k {
                    prep.blocks8(points, |b, block| {
                        tile[b * k * 32..(b + 1) * k * 32].copy_from_slice(block);
                    });
                } else {
                    for (xs, out) in points.chunks_exact(k).zip(tile.chunks_exact_mut(k * 32)) {
                        prep.block(xs, out);
                    }
                }
            });
            enc += now.elapsed();
            let now = Instant::now();
            let first = leaf(i, start);
            oracle::batch(o, &mut nodes[first..first + count], &|j, buf| {
                row_bytes(&dst[32 * j..32 * (j + 1)], buf);
                header(buf, i, first + j);
            });
            hashing += now.elapsed();
        }
    }
    drop(rows);
    let leaves = t.elapsed();
    for depth in (0..LEVELS[i].height).rev() {
        let start = 1 << depth;
        let end = n.min(start * 2);
        let (before, after) = nodes.split_at_mut(end);
        oracle::batch(o, &mut before[start..], &|j, buf| {
            let x = 2 * (start + j) - end;
            pair(buf, i, start + j, &after[x], &after[x + 1]);
        });
    }
    eprintln!(
        "L{i} encode {enc:?} leaves {:?} nodes {:?}",
        hashing,
        t.elapsed() - leaves
    );
    Tree { nodes, coefficients: f.to_vec(), points: pts }
}
pub fn choose(o: &dyn Oracle, i: usize, state: Digest) -> (u64, Vec<usize>, Digest) {
    let mut hashes = vec![[0; 32]; 1 << 18];
    let mut best = None;
    let mut offset = 0;
    while offset < BUDGET[i] || best.is_none() {
        let len = if offset < BUDGET[i] {
            (BUDGET[i] - offset).min(hashes.len())
        } else {
            hashes.len()
        };
        oracle::batch_nonces(o, &state, offset as u64, &mut hashes[..len]);
        for (j, h) in hashes[..len].iter().enumerate() {
            if codec::pow_lane(h) >= LEVELS[i].query_t {
                continue;
            }
            let (pos, last) = positions(o, i, *h);
            let bytes = path(i, &pos)
                .into_iter()
                .map(|u| width(i, u))
                .sum::<usize>();
            let candidate = (bytes, (offset + j) as u64, pos, last);
            if best.as_ref().is_none_or(|old| candidate < *old) {
                best = Some(candidate);
            }
            if offset >= BUDGET[i] {
                break;
            }
        }
        offset += len;
    }
    let (size, nonce, pos, last) = best.unwrap();
    eprintln!("L{i} search {offset} trials, {size} sibling bytes");
    (nonce, pos, last)
}
