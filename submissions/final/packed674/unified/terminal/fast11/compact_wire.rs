//! 17/11/9 transport. Offsets are relative to the end of the packed front.
//! The zero suffix of each L0 row becomes wire storage.
use super::wire::{FIXED as PATHS, FRONT};
use super::placement::SUFFIX;
const TABLE: usize = FRONT + 1472 - SUFFIX;
const SAVE: usize = NONCES.len() * 8 + 17 * SUFFIX - 48;
pub(super) const NONCES: [(usize, usize); 21] = [
    (FRONT + 32, 21),
    (FRONT + 184, 10),
    (FRONT + 352, 21),
    (FRONT + 552, 21),
    (FRONT + 768, 22),
    (FRONT + 1000, 22),
    (FRONT + 1104, 15),
    (FRONT + 1208, 35),
    (FRONT + 5568, 12),
    (FRONT + 5736, 15),
    (FRONT + 5936, 15),
    (FRONT + 6152, 16),
    (FRONT + 6384, 16),
    (FRONT + 6488, 11),
    (FRONT + 6592, 37),
    (FRONT + 9416, 12),
    (FRONT + 9584, 12),
    (FRONT + 9784, 12),
    (FRONT + 10000, 12),
    (FRONT + 10232, 13),
    (FRONT + 12352, 34),
];
fn holes() -> impl Iterator<Item = std::ops::Range<usize>> {
    NONCES
        .iter()
        .map(|&(i, _)| i..i + 8)
        .chain((0..17).map(|p| {
            let off = TABLE + 256 * p;
            off + if p == 0 { 48 } else { 0 }..off + SUFFIX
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
        if out[at..at + SUFFIX].iter().any(|&a| a != 0) {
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
        out[at..at + SUFFIX].fill(0);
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
                (0, FRONT),
                (FRONT, 32),
                (FRONT + 1072, 32),
                (FRONT + 6456, 32),
                (FRONT + 1008, 64),
                (FRONT + 6392, 64),
                (FRONT + 10240, 2112),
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
