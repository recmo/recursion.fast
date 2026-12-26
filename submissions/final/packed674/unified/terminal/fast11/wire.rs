//! Convert the prover's transcript order to the verifier's logical layout.
//! The sparse transport is applied only after the fixed fields and paths are in place.
use super::front;

pub const FRONT: usize = front::PACKED;
pub const HEADER: usize = 840;
pub const SEED: usize = 136;
pub const OPENING: usize = SEED + front::LOGICAL - HEADER;

// Row starts are relative to the seed. L2 reconstructs its last field.
pub(super) const L0_START: usize = FRONT + 1_216;
pub(super) const L0_ROWS: usize = 17;
pub(super) const ROW: usize = 256;
const ENDS: [usize; 3] = [
    L0_START + L0_ROWS * ROW,
    FRONT + 6_600 + 11 * ROW,
    FRONT + 12_360 + 9 * (ROW - 16),
];
pub const FIXED: usize = ENDS[2];

/// Move only the sibling paths. The verifier still reads the original seed and fields.
pub fn assemble(header: &[u8], body: &[u8], sizes: [usize; 3]) -> Vec<u8> {
    let (prefix, mut openings) = body.split_at(OPENING);
    let (seed, reductions) = prefix.split_at(SEED);
    let mut logical = front::pack(&[header, reductions].concat()).expect("front nonce overflow");
    logical.reserve(SEED + openings.len());
    logical.extend_from_slice(seed);
    let mut paths = [&[][..]; 3];
    for ((end, size), path) in ENDS.into_iter().zip(sizes).zip(&mut paths) {
        let (fields, tail) = openings.split_at(end - logical.len());
        logical.extend_from_slice(fields);
        (*path, openings) = tail.split_at(size);
    }
    assert!(openings.is_empty());
    for path in paths {
        logical.extend_from_slice(path);
    }
    logical
}
