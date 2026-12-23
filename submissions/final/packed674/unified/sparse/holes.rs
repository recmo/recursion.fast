//! 17/12/10 transport with roots, high polynomials and front at unchanged offsets.
//! The logical 64-byte zero suffix of each L0 row becomes wire storage.
const PATHS: usize = 21224;
const TABLE: usize = 7616;
const SAVE: usize = 1208;
const NONCES: [(usize, usize); 21] = [
    (6240, 21),
    (6392, 10),
    (6560, 21),
    (6760, 21),
    (6976, 22),
    (7208, 22),
    (7312, 15),
    (7416, 38),
    (11776, 12),
    (11944, 15),
    (12144, 15),
    (12360, 16),
    (12592, 16),
    (12696, 11),
    (12800, 36),
    (15880, 12),
    (16048, 12),
    (16248, 12),
    (16464, 12),
    (16696, 13),
    (18816, 32),
];
fn holes() -> impl Iterator<Item = std::ops::Range<usize>> {
    NONCES
        .iter()
        .map(|&(i, _)| i..i + 8)
        .chain((0..17).map(|p| {
            let off = TABLE + 256 * p;
            off + if p == 0 { 48 } else { 0 }..off + 64
        }))
}
pub fn encode(logical: &[u8]) -> Option<Vec<u8>> {
    if logical.len() < PATHS + SAVE {
        return None;
    }
    let (front, tail) = logical.split_at(logical.len() - SAVE);
    let mut out = front.to_vec();
    for p in 0..17 {
        let at = TABLE + 256 * p;
        if out[at..at + 64].iter().any(|&a| a != 0) {
            return None;
        }
    }
    let mut bit = 0;
    for (p, n) in NONCES {
        let v = u64::from_le_bytes(logical[p..p + 8].try_into().ok()?);
        if v >= 1u64 << n {
            return None;
        }
        for j in 0..n {
            out[TABLE + bit / 8] |= (((v >> j) & 1) as u8) << (bit % 8);
            bit += 1;
        }
    }
    assert_eq!(bit, 384);
    let mut i = 0;
    for h in holes() {
        let next = i + h.len();
        out[h].copy_from_slice(&tail[i..next]);
        i = next;
    }
    assert_eq!(i, SAVE);
    Some(out)
}
pub fn decode(pi: &[u8]) -> Option<Vec<u8>> {
    if pi.len() < PATHS {
        return None;
    }
    let mut out = pi.to_vec();
    for h in holes() {
        out.extend_from_slice(&pi[h]);
    }
    for p in 0..17 {
        let at = TABLE + 256 * p;
        out[at..at + 64].fill(0);
    }
    let mut bit = 0;
    for (p, n) in NONCES {
        let mut v = 0u64;
        for j in 0..n {
            v |= (((pi[TABLE + bit / 8] >> (bit % 8)) & 1) as u64) << j;
            bit += 1;
        }
        out[p..p + 8].copy_from_slice(&v.to_le_bytes());
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unchanged_addresses() {
        for n in [PATHS, PATHS + 1, 43001] {
            let b: Vec<_> = (0..n).map(|x| (x * 59 + x / 251) as u8).collect();
            let logical = decode(&b).unwrap();
            assert_eq!(logical.len(), b.len() + SAVE);
            assert_eq!(encode(&logical).unwrap(), b);
            for (p, len) in [
                (0, 6208),
                (6208, 32),
                (7280, 32),
                (12664, 32),
                (7216, 64),
                (12600, 64),
                (16704, 2112),
            ] {
                assert_eq!(b[p..p + len], logical[p..p + len]);
            }
            for (p, w) in NONCES {
                let mut bad = logical.clone();
                bad[p..p + 8].copy_from_slice(&(1u64 << w).to_le_bytes());
                assert!(encode(&bad).is_none());
            }
        }
        assert!(decode(&vec![0; PATHS - 1]).is_none());
        assert!(encode(&vec![0; PATHS + SAVE - 1]).is_none());
    }
}

// Only the last layer knows the lengths of both earlier paths. Keep the
// smallest eligible candidate in a whole deterministic batch, then stop
// if the signed proof's pi field will be strictly below 40 KiB.
pub fn fits(level: usize, prior: usize, path: usize) -> bool {
    level == 2 && prior + path < 40 * 1024 - (PATHS - SAVE)
}

#[test]
fn last_layer_budget() {
    for level in 0..2 {
        assert!(!fits(level, 0, 0));
    }
    let prior = 9147 + 6567;
    assert!(fits(2, prior, 4762));
    assert!(fits(2, prior, 20943 - prior));
    assert!(!fits(2, prior, 20944 - prior));
    assert!(!fits(2, 22000, 1));
}
