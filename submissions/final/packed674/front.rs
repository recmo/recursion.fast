// Canonical codec for the header, sponge, typed, bus and ring phases.
// The commitment seed group is interleaved by the transcript, not the wire.
include!("slots.rs");

const MAGIC: &[u8; 8] = b"Slvm6\0\0\x03";
fn header() -> Vec<u8> {
    [MAGIC.as_slice(), &1u64.to_le_bytes(), &131072u64.to_le_bytes()].concat()
}

pub fn pack(logical: &[u8]) -> Option<Vec<u8>> {
    let mut input = logical.strip_prefix(header().as_slice())?;
    let mut data = vec![0; 8];
    let mut stream = [0u8; 126];
    let mut bit = 0;
    for &(tag, n) in SLOTS {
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
    if !input.is_empty() || bit != 1002 || data.len() != 6104 {
        return None;
    }
    data[0] = MAGIC[0];
    data[1..7].copy_from_slice(&stream[..6]);
    data[7] = MAGIC[7];
    data.extend_from_slice(&stream[6..]);
    Some(data)
}

// Every nonce exercises its top bit. Cross-word boundaries and the six
// unused bits at the end of the stream are covered by the Lean reader.
pub fn fixture(path: &str) {
    let mut logical = header();
    for (i, &(tag, n)) in SLOTS.iter().enumerate() {
        if tag == 0 {
            for j in 0..8*n {
                logical.push((i*37 + j*71) as u8);
            }
        } else {
            let nonce = (1u64 << (n-1)) | ((i as u64 * 11) % (1 << n));
            logical.extend_from_slice(&nonce.to_le_bytes());
        }
    }
    let wire = pack(&logical).unwrap();
    assert_eq!((logical.len(), wire.len()), (7256, 6224));
    let mut overflow = logical.clone();
    overflow[7248..].copy_from_slice(&(1u64 << 20).to_le_bytes());
    assert!(pack(&overflow).is_none());
    assert!(pack(&logical[..7255]).is_none());
    std::fs::write(path, wire).unwrap();
    std::fs::write(format!("{path}.raw"), logical).unwrap();
}
