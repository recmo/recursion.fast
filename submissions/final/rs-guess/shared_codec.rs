// Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
// The compact grid uses five halvings. Keep field elements in native wire order.
pub const SIZE: usize = 4456;
const DATA_END: usize = 4376;
const LOGICAL: usize = 5120;
const MAGIC: [u8; 8] = *b"Slvm6\0\0\x03";

pub fn slots() -> Vec<(usize, usize)> {
    let mut s = vec![(0, 11)];
    s.extend([(0, 6); 6]);
    s.extend([(3, 7); 15]);
    s.extend([(4, 8); 5]);
    s.push((3, 0));
    s.extend([(4, 8); 4]);
    s.extend([(9, 8), (0, 7), (0, 6)]);
    s.extend([(2, 7); 15]);
    s.extend([(3, 7); 6]);
    s.push((1, 0));
    s.extend([(3, 7); 3]);
    s.push((4, 8));
    s.extend([(2, 7); 15]);
    s.extend([(3, 7); 9]);
    s.extend([(4, 8), (1, 7)]);
    s.extend([(1, 7); 5]);
    s.push((0, 20));
    s
}

fn location(bit: usize) -> usize {
    if bit < 48 { 1 + bit / 8 } else { DATA_END + (bit - 48) / 8 }
}

fn prefix() -> [u8;24] {
    let mut p = [0;24];
    p[..8].copy_from_slice(&MAGIC);
    p[8..16].copy_from_slice(&1u64.to_le_bytes());
    p[16..].copy_from_slice(&131072u64.to_le_bytes());
    p
}

pub fn pack(logical: &[u8]) -> Option<[u8; SIZE]> {
    if logical.len() != LOGICAL || logical[..24] != prefix() {
        return None;
    }
    let mut out = [0; SIZE];
    out[0] = 0x53;
    out[7] = 3;
    out[8..824].copy_from_slice(&logical[24..840]);
    let (mut src, mut dst, mut bit) = (840, 824, 0);
    for (n,w) in slots() {
        let k = n * 16;
        out[dst..dst+k].copy_from_slice(&logical[src..src+k]);
        src += k;
        dst += k;
        if w != 0 {
            let nonce = u64::from_le_bytes(logical[src..src+8].try_into().ok()?);
            if nonce >> w != 0 { return None; }
            for b in 0..w {
                out[location(bit)] |= (((nonce >> b) & 1) as u8) << (bit%8);
                bit += 1;
            }
            src += 8;
        }
    }
    assert_eq!((src,dst,bit),(LOGICAL,DATA_END,659));
    Some(out)
}

pub fn expand(data: &[u8]) -> Option<Vec<u8>> {
    if data.len() < SIZE || data[0] != 0x53 || data[7] != 3 ||
        data[SIZE-4] >> 3 != 0 || data[SIZE-3..SIZE] != [0;3] {
        return None;
    }
    let mut out = Vec::with_capacity(LOGICAL);
    out.extend(prefix());
    out.extend_from_slice(&data[8..824]);
    let (mut src,mut bit)=(824,0);
    for (n,w) in slots() {
        out.extend_from_slice(&data[src..src+16*n]);
        src += 16*n;
        if w != 0 {
            let mut nonce = 0u64;
            for b in 0..w {
                nonce |= (((data[location(bit)] >> (bit%8)) & 1) as u64) << b;
                bit += 1;
            }
            out.extend(nonce.to_le_bytes());
        }
    }
    assert_eq!((src,out.len(),bit),(DATA_END,LOGICAL,659));
    Some(out)
}

#[test]
fn round_trip() {
    for seed in 0..16 {
        let mut bytes: [u8;SIZE] = std::array::from_fn(|i| (seed*31 + i*73) as u8);
        bytes[0] = 0x53;
        bytes[7] = 3;
        bytes[SIZE-4] &= 7;
        bytes[SIZE-3..].fill(0);
        let mut body = expand(&bytes).unwrap();
        assert_eq!(pack(&body).unwrap(),bytes);
        if seed == 0 {
            if let Some(path) = std::env::var_os("SHARED_FIXTURE") {
                let dir = std::path::Path::new(&path);
                std::fs::write(dir.join("packed.bin"), bytes).unwrap();
                std::fs::write(dir.join("logical.bin"), &body).unwrap();
            }
        }
        let mut offset = 840;
        for (n,w) in slots() {
            offset += n*16;
            if w > 0 {
                body[offset+w/8] ^= 1 << (w%8);
                assert!(pack(&body).is_none());
                body[offset+w/8] ^= 1 << (w%8);
                offset += 8;
            }
        }
        for bit in 659..688 {
            bytes[location(bit)] ^= 1 << (bit%8);
            assert!(expand(&bytes).is_none());
            bytes[location(bit)] ^= 1 << (bit%8);
        }
        assert!(expand(&bytes[..SIZE-1]).is_none());
    }
}
