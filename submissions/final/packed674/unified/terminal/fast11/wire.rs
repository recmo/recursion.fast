//! Convert the prover's transcript order to the verifier's logical layout.
//! The sparse transport is applied only after the fixed fields and paths are in place.
use super::{LEVELS, front, tree::opening_bytes};

pub const FRONT: usize = front::PACKED;
pub const HEADER: usize = 840;
pub const SEED: usize = 136;
pub const OPENING: usize = SEED + front::LOGICAL - HEADER;

// Each level sends its reductions and query nonce, then the opened rows.
// Only L2 omits the final field, which the reader reconstructs.
pub(super) const L0_ROWS: usize = LEVELS[0].queries;
pub(super) const L0_START: usize = FRONT + 1_216;
pub(super) const L1: usize = L0_START + L0_ROWS * opening_bytes(0);
pub(super) const L2: usize = L1 + 1_032 + LEVELS[1].queries * opening_bytes(1);
pub const FIXED: usize = L2 + 2_944 + LEVELS[2].queries * opening_bytes(2);
const ENDS: [usize; 3] = [L1, L2, FIXED];

/// Write a bounded nonce into a zeroed bit stream, least significant bit first.
pub(super) fn write_nonce(dst: &mut [u8], bit: &mut usize, value: u64, width: usize) -> Option<()> {
    if value >= 1u64 << width {
        return None;
    }
    for j in 0..width {
        dst[*bit / 8] |= (((value >> j) & 1) as u8) << (*bit % 8);
        *bit += 1;
    }
    Some(())
}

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
