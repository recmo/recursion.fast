// Canonical codec for the header, sponge, typed, bus and ring phases.
// The commitment seed group is interleaved by the transcript, not the wire.
use super::batch;

fn slots() -> impl Iterator<Item = (usize, usize)> {
    // Header and three sponge phases, followed by typed rows and wiring.
    let rounds = |count, words, bits| std::iter::repeat_n([(0, words), (3, bits)], count).flatten();
    let segment = || {
        rounds(15, 4, 7)
            .chain(rounds(9, 6, 7))
            .chain(rounds(1, 8, 8))
    };
    rounds(1, 102, 11)
        .chain(rounds(15, 6, 7))
        .chain(rounds(9, 8, 8))
        .chain(rounds(1, 18, 8))
        .chain(segment())
        .chain(segment())
        .chain(std::iter::repeat_n((3, 6), 20))
        .chain(rounds(20, 4, 7))
        .chain([(0, 6), (3, 7)])
        .chain(rounds(21, 4, 7))
        .chain([(0, 2), (3, 7)])
        .chain(batch::TAIL.iter().copied())
}

const fn lengths() -> (usize, usize, usize) {
    let mut data = 5592;
    let mut bits = 969;
    let mut logical = 6720;
    let mut i = 0;
    while i < batch::TAIL.len() {
        let (tag, n) = batch::TAIL[i];
        if tag == 0 {
            data += 8 * n;
            logical += 8 * n;
        } else {
            bits += n;
            logical += 8;
        }
        i += 1;
    }
    (data, bits, logical)
}
const DATA: usize = lengths().0;
const BITS: usize = lengths().1;
pub const LOGICAL: usize = lengths().2;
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
    for (tag, n) in slots() {
        if tag == 0 {
            let (block, rest) = input.split_at_checked(8 * n)?;
            data.extend_from_slice(block);
            input = rest;
        } else {
            let (block, rest) = input.split_at_checked(8)?;
            let nonce = u64::from_le_bytes(block.try_into().ok()?);
            if tag != 3 || nonce >= 1 << n {
                return None;
            }
            for j in 0..n {
                stream[bit / 8] |= (((nonce >> j) & 1) as u8) << (bit % 8);
                bit += 1;
            }
            input = rest;
        }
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
    for (i, (tag, n)) in slots().enumerate() {
        if tag == 0 {
            for j in 0..8 * n {
                logical.push((i * 37 + j * 71) as u8);
            }
        } else {
            let nonce = (1u64 << (n - 1)) | ((i as u64 * 11) % (1 << n));
            logical.extend_from_slice(&nonce.to_le_bytes());
        }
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
