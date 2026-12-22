//! Preserve absorption and query order. Only the serialized proof moves its
//! three variable-length Merkle multiproofs after all the fixed-width data.
pub const FRONT: usize = 6_224;
pub const SEED: usize = 136;
pub const FIXED: usize = 22_776;

pub fn paths_last(pi: &[u8], sizes: [usize; 3], front: usize) -> Vec<u8> {
    let skipped = FRONT - front;
    let mut out = Vec::with_capacity(pi.len());
    let mut rest = pi;
    let mut siblings = [&[][..]; 3];
    for (i, end) in [7_440 + 21 * 256, 13_848 + 14 * 256, 20_376 + 10 * 240]
        .into_iter().enumerate()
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
