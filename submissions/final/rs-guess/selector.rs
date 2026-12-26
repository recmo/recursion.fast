// Included in the experimental terminal's tree module after tree_shared.rs.
const WINDOW: u64 = 1 << 20;
#[derive(Default)]
pub(super) struct Search {
    work: u64,
    prefix: usize,
}

impl Search {
    pub(super) fn choose(&mut self, o: &dyn Oracle, i: usize, state: Digest,
                         probes: u64) -> (u64, Vec<usize>, Digest) {
        let t = LEVELS[i].query_t;
        let (first, hash, _) = fs6::transcript::least_nonce_t(o, &state, t);
        let limit = 1u64 << QUERY_BITS[i];
        assert!(first < limit);
        let (pos, last) = positions(o, i, hash);
        let cost = |p: &[usize]| path(i, p).into_iter().map(|u| width(i, u)).sum::<usize>();
        let mut best = (cost(&pos), first, pos, last);
        let mut start = first + 1;
        self.work += start;
        let mut buf = Vec::new();
        while start + WINDOW <= limit &&
              continue_search(i, self.work + probes, self.prefix, best.0) {
            // The batch helper spreads contiguous chunks over the oracle's
            // workers. Scan returned answers in nonce order in both modes.
            buf.resize(1 << 16, [0u8; 32]);
            for chunk in (0..WINDOW).step_by(buf.len()) {
                oracle::batch_nonces(o, &state, start + chunk, &mut buf);
                for (j, &answer) in buf.iter().enumerate() {
                    if codec::pow_ok_t(&answer, t) {
                        let (pos, last) = positions(o, i, answer);
                        let bytes = cost(&pos);
                        if bytes < best.0 {
                            best = (bytes, start + chunk + j as u64, pos, last);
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
