//! 17/11/9 transport. Offsets are relative to the end of the packed front.
//! The zero suffix of each L0 row becomes wire storage.
use super::placement::SUFFIX;
use super::wire::{FIXED as PATHS, FRONT, L0_ROWS, L0_START, ROW};
const TABLE: usize = L0_START + ROW - SUFFIX;
const PACKED_NONCES: usize = {
    let mut bits = 0;
    let mut i = 0;
    while i < NONCES.len() {
        bits += NONCES[i].1;
        i += 1;
    }
    assert!(bits % 8 == 0 && bits / 8 <= SUFFIX);
    bits / 8
};
pub(super) const SAVE: usize = NONCES.len() * 8 + L0_ROWS * SUFFIX - PACKED_NONCES;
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
    NONCES.iter().map(|&(i, _)| i..i + 8).chain((0..L0_ROWS).map(|p| {
        let off = TABLE + ROW * p;
        off + if p == 0 { PACKED_NONCES } else { 0 }..off + SUFFIX
    }))
}
pub fn encode(logical: &[u8]) -> Option<Vec<u8>> {
    if logical.len() < PATHS + SAVE {
        return None;
    }
    let (front, tail) = logical.split_at(logical.len() - SAVE);
    let mut out = front.to_vec();
    for p in 0..L0_ROWS {
        let at = TABLE + ROW * p;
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
    assert_eq!(bit, PACKED_NONCES * 8);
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
    for p in 0..L0_ROWS {
        let at = TABLE + ROW * p;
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

#[test]
fn transport_boundaries() {
    assert!(decode(&vec![0; PATHS - 1]).is_none());
    let bytes: Vec<_> = (0..PATHS).map(|i| (i * 59 + i / 251) as u8).collect();
    let mut logical = decode(&bytes).unwrap();
    assert_eq!(encode(&logical).unwrap(), bytes);
    assert!(encode(&logical[1..]).is_none());
    for (p, width) in NONCES {
        let saved = logical[p..p + 8].to_vec();
        logical[p..p + 8].copy_from_slice(&(1u64 << width).to_le_bytes());
        assert!(encode(&logical).is_none());
        logical[p..p + 8].copy_from_slice(&saved);
    }
    logical[TABLE] = 1;
    assert!(encode(&logical).is_none());
}
