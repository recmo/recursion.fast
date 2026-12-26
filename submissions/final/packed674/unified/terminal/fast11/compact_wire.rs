//! Nonce offsets are relative to the start of each level.
//! The zero suffix of each L0 row becomes wire storage.
use super::wire::{FIXED as PATHS, FRONT, L0_ROWS, L0_START, L1, L2, write_nonce};
use super::{QUERY_BITS, ROW, SUFFIX};
const TABLE: usize = L0_START + ROW - SUFFIX;
const PACKED_NONCES: usize = {
    let mut bits = 0;
    let mut i = 0;
    while i < NONCES.len() {
        bits += NONCES[i].1;
        i += 1;
    }
    assert!(bits % 8 == 0 && bits / 8 <= SUFFIX * L0_ROWS);
    bits / 8
};
pub(super) const SAVE: usize = NONCES.len() * 8 + L0_ROWS * SUFFIX - PACKED_NONCES;
const NONCES: [(usize, usize); 21] = [
    (FRONT + 32, 21),
    (FRONT + 184, 10),
    (FRONT + 352, 21),
    (FRONT + 552, 21),
    (FRONT + 768, 22),
    (FRONT + 1000, 22),
    (FRONT + 1104, 15),
    (FRONT + 1208, QUERY_BITS[0]),
    (L1, 12),
    (L1 + 168, 15),
    (L1 + 368, 15),
    (L1 + 584, 16),
    (L1 + 816, 16),
    (L1 + 920, 11),
    (L1 + 1024, QUERY_BITS[1]),
    (L2, 12),
    (L2 + 168, 12),
    (L2 + 368, 12),
    (L2 + 584, 12),
    (L2 + 816, 13),
    (L2 + 2936, QUERY_BITS[2]),
];
// For 14 columns the first 13 nonces must end at bit 256. Exchanging a
// 22-bit fold nonce with the 37-bit query nonce puts every field in a
// single row suffix, so the extractor can use ordinary bit slices.
fn stream_order() -> [(usize, usize); 21] {
    let mut order = NONCES;
    if SUFFIX == 32 {
        order.swap(4, 14);
    }
    order
}

fn holes() -> impl Iterator<Item = std::ops::Range<usize>> {
    NONCES
        .iter()
        .map(|&(i, _)| i..i + 8)
        .chain((0..L0_ROWS).map(|p| {
            let off = TABLE + ROW * p;
            off + PACKED_NONCES.saturating_sub(p * SUFFIX).min(SUFFIX)..off + SUFFIX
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
    let mut packed = [0u8; PACKED_NONCES];
    let mut bit = 0;
    for (p, n) in stream_order() {
        let v = u64::from_le_bytes(logical[p..p + 8].try_into().ok()?);
        write_nonce(&mut packed, &mut bit, v, n)?;
    }
    assert_eq!(bit, PACKED_NONCES * 8);
    // A shorter zero suffix may spill the nonce stream into the next row.
    for (row, chunk) in packed.chunks(SUFFIX).enumerate() {
        let start = TABLE + row * ROW;
        out[start..start + chunk.len()].copy_from_slice(chunk);
    }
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
    for (p, n) in stream_order() {
        let mut v = 0u64;
        for j in 0..n {
            let byte = bit / 8;
            let at = TABLE + byte / SUFFIX * ROW + byte % SUFFIX;
            v |= (((pi[at] >> (bit % 8)) & 1) as u64) << j;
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
