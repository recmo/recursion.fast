// Canonical codec for the header, sponge, typed, bus and ring phases.
// The commitment seed group is interleaved by the transcript, not the wire.
use super::batch;

// Each round sends a fixed number of words followed by one bounded nonce.
// (repetitions, data words, nonce bits), in transcript order.
const ROUNDS: &[(usize, usize, usize)] = &[
    (1, 102, 11),
    (15, 6, 7),
    (9, 8, 8),
    (1, 18, 8),
    (15, 4, 7),
    (9, 6, 7),
    (1, 8, 8),
    (15, 4, 7),
    (9, 6, 7),
    (1, 8, 8),
    (20, 0, 6),
    (20, 4, 7),
    (1, 6, 7),
    (21, 4, 7),
    (1, 2, 7),
    (batch::ROUNDS, 2, 7),
    (1, 0, 20),
];

fn rounds() -> impl Iterator<Item = (usize, usize)> {
    ROUNDS
        .iter()
        .flat_map(|&(count, words, bits)| std::iter::repeat_n((8 * words, bits), count))
}

const SIZES: (usize, usize, usize) = {
    let (mut data, mut bits, mut logical) = (8, 0, 24);
    let mut i = 0;
    while i < ROUNDS.len() {
        let (count, words, width) = ROUNDS[i];
        data += count * words * 8;
        bits += count * width;
        logical += count * (words + 1) * 8;
        i += 1;
    }
    (data, bits, logical)
};
const DATA: usize = SIZES.0;
const BITS: usize = SIZES.1;
pub const LOGICAL: usize = SIZES.2;
pub const PACKED: usize = DATA + (BITS - 48).div_ceil(64) * 8;

const MAGIC: &[u8; 8] = b"Slvm6\0\0\x03";
fn header() -> Vec<u8> {
    [
        MAGIC.as_slice(),
        &1u64.to_le_bytes(),
        &131072u64.to_le_bytes(),
    ]
    .concat()
}

pub fn pack(logical: &[u8]) -> Option<Vec<u8>> {
    let mut input = logical.strip_prefix(header().as_slice())?;
    let mut data = vec![0; 8];
    let mut stream = [0u8; PACKED - DATA + 6];
    let mut bit = 0;
    for (bytes, width) in rounds() {
        let (block, rest) = input.split_at_checked(bytes)?;
        data.extend_from_slice(block);
        let (nonce, rest) = rest.split_at_checked(8)?;
        super::wire::write_nonce(
            &mut stream,
            &mut bit,
            u64::from_le_bytes(nonce.try_into().ok()?),
            width,
        )?;
        input = rest;
    }
    if !input.is_empty() || bit != BITS || data.len() != DATA {
        return None;
    }
    data[0] = MAGIC[0];
    data[1..7].copy_from_slice(&stream[..6]);
    data[7] = MAGIC[7];
    data.extend_from_slice(&stream[6..]);
    Some(data)
}

// Every nonce exercises its top bit, including across word boundaries.
pub fn fixture(path: &str) {
    let mut logical = header();
    let mut i = 0;
    for (bytes, width) in rounds() {
        if bytes != 0 {
            logical.extend((0..bytes).map(|j| (i * 37 + j * 71) as u8));
            i += 1;
        }
        let nonce = (1u64 << (width - 1)) | ((i as u64 * 11) % (1 << width));
        logical.extend_from_slice(&nonce.to_le_bytes());
        i += 1;
    }
    let wire = pack(&logical).unwrap();
    assert_eq!((logical.len(), wire.len()), (LOGICAL, PACKED));
    let mut overflow = logical.clone();
    overflow[LOGICAL - 8..].copy_from_slice(&(1u64 << 20).to_le_bytes());
    assert!(pack(&overflow).is_none());
    assert!(pack(&logical[..LOGICAL - 1]).is_none());
    std::fs::write(path, wire).unwrap();
    std::fs::write(format!("{path}.raw"), logical).unwrap();
}
