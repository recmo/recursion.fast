// Included in the experimental terminal's tree module after tree_shared.rs.
const WINDOW: u64 = 1 << 20;

// Each service worker keeps one batch of answers hot while scanning it.
// Claim contiguous batches in nonce order. During the mandatory search a
// hit can only discard later batches, and run_wide joins every earlier one.
// Optional windows must retain all hits, ordered for the size tie-break.
fn service_hits(o: &dyn Oracle, workers: usize, state: &Digest, t: u64,
                start: u64, limit: u64, least_only: bool) -> Vec<(u64, Digest)> {
    use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
    let next = AtomicU64::new(start);
    let end = AtomicU64::new(limit);
    let hits = std::sync::Mutex::new(Vec::new());
    let scan = |_| {
        let mut buf = vec![[0u8; 32]; oracle::CHUNK];
        loop {
            let base = next.fetch_add(oracle::CHUNK as u64, Relaxed);
            let stop = end.load(Relaxed);
            if base >= stop {
                break;
            }
            let count = buf.len().min((stop - base) as usize);
            o.ask_nonces_here(state, base, &mut buf[..count]);
            for (j, answer) in buf[..count].iter().enumerate() {
                if codec::pow_ok_t(answer, t) {
                    let nonce = base + j as u64;
                    hits.lock().unwrap().push((nonce, *answer));
                    if least_only {
                        end.fetch_min(nonce, Relaxed);
                        return;
                    }
                }
            }
        }
    };
    if !o.run_wide(workers, &scan) {
        scan(0);
    }
    let mut hits = hits.into_inner().unwrap();
    hits.sort_unstable_by_key(|&(nonce, _)| nonce);
    hits
}

#[derive(Default)]
pub(super) struct Search {
    work: u64,
    prefix: usize,
}

impl Search {
    pub(super) fn choose(&mut self, o: &dyn Oracle, i: usize, state: Digest,
                         probes: u64) -> (u64, Vec<usize>, Digest) {
        let t = LEVELS[i].query_t;
        let limit = 1u64 << QUERY_BITS[i];
        let (first, hash) = if let Some(workers) = o.wide_conns() {
            service_hits(o, workers, &state, t, 0, limit, true)[0]
        } else {
            let (nonce, answer, _) = fs6::transcript::least_nonce_t(o, &state, t);
            (nonce, answer)
        };
        assert!(first < limit);
        let (pos, last) = positions(o, i, hash);
        let cost = |p: &[usize]| path(i, p).into_iter().map(|u| width(i, u)).sum::<usize>();
        let mut best = (cost(&pos), first, pos, last);
        let mut start = first + 1;
        self.work += start;
        let mut buf = Vec::new();
        while start + WINDOW <= limit &&
              continue_search(i, self.work + probes, self.prefix, best.0) {
            let mut consider = |nonce, answer| {
                let (pos, last) = positions(o, i, answer);
                let bytes = cost(&pos);
                if bytes < best.0 {
                    best = (bytes, nonce, pos, last);
                }
            };
            if let Some(workers) = o.wide_conns() {
                for (nonce, answer) in service_hits(o, workers, &state, t, start, start + WINDOW, false) {
                    consider(nonce, answer);
                }
            } else {
                buf.resize(1 << 16, [0u8; 32]);
                for chunk in (0..WINDOW).step_by(buf.len()) {
                    oracle::batch_nonces(o, &state, start + chunk, &mut buf);
                    for (j, &answer) in buf.iter().enumerate() {
                        if codec::pow_ok_t(&answer, t) {
                            consider(start + chunk + j as u64, answer);
                        }
                    }
                }
            }
            start += WINDOW;
            self.work += WINDOW;
        }
        self.prefix += best.0;
        eprintln!("L{i} first {first}, selected {}, {start} trials, {} sibling bytes", best.1, best.0);
        (best.1, best.2, best.3)
    }
}

#[test]
fn service_nonce_batches_preserve_order_and_tail() {
    struct Mock;
    impl Oracle for Mock {
        fn name(&self) -> &'static str { "mock" }
        fn ask(&self, q: &[u8]) -> Digest {
            let nonce = u64::from_le_bytes(q[32..].try_into().unwrap());
            let mut answer = [0; 32];
            answer[..8].copy_from_slice(&nonce.to_le_bytes());
            answer[16..24].copy_from_slice(&(nonce % 4099).to_le_bytes());
            answer
        }
        fn run_wide(&self, n: usize, f: &(dyn Fn(usize) + Sync)) -> bool {
            if n == 1 { return false; }
            std::thread::scope(|s| {
                for j in 0..n { s.spawn(move || f(j)); }
            });
            true
        }
    }

    for workers in [1, 8] {
        let find = |lo, hi, least| service_hits(&Mock, workers, &[0; 32], 1, lo, hi, least);
        assert!(find(7, 4099, false).is_empty());
        let hits = find(8, 12300, false);
        assert_eq!(hits.iter().map(|h| h.0).collect::<Vec<_>>(), [4099, 8198, 12297]);
        assert_eq!(find(8, 12300, true)[0], hits[0]);
        assert_eq!(find(12297, 12298, true)[0], hits[2]);
    }
}
