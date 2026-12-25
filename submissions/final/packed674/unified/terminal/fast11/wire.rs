//! Preserve absorption and query order. Only the serialized proof moves its
//! three variable-length Merkle multiproofs after all the fixed-width data.
pub const FRONT: usize = super::front::PACKED;
pub const SEED: usize = 136;
pub const FIXED: usize = FRONT + 14_520;

pub fn paths_last(pi: &[u8], sizes: [usize; 3], front: usize) -> Vec<u8> {
    let skipped = FRONT - front;
    let mut out = Vec::with_capacity(pi.len());
    let mut rest = pi;
    let mut siblings = [&[][..]; 3];
    for (i, end) in [
        FRONT + 1_216 + 17 * 256,
        FRONT + 6_600 + 11 * 256,
        FRONT + 12_360 + 9 * 240,
    ]
    .into_iter()
    .enumerate()
    {
        let (fields, tail) = rest.split_at(end - skipped - out.len());
        out.extend_from_slice(fields);
        (siblings[i], rest) = tail.split_at(sizes[i]);
    }
    assert!(rest.is_empty());
    assert_eq!(out.len(), FIXED - skipped);
    for path in siblings {
        out.extend_from_slice(path);
    }
    out
}
