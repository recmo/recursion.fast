//! TerminalPlacement and TerminalView use unpacked K words. Only the
//! opening protocol sees the pair of low-subfield limbs for each word.
use crate::{format, keccak::Digest, rows};
use keccak256::{PI, RC, RHO};
use verifier::subdomain::{contract, expand};

pub const WORDS: usize = 1 << 20;
pub const ROWS: usize = 2560;
pub const ACTIVE: usize = 29 * 128;
pub const PAGE: usize = 16384;
pub const STREAM: usize = 29 << 15;
pub const SIG: usize = STREAM + 34875;
pub const X: usize = 992 << 10;
pub const BIT: usize = 127 << 13;
pub const TRACE: usize = 2052;
pub const SIG_Y: usize = WORDS + 65536;
pub const PUB_Y: usize = SIG_Y + 2048;
pub const XS_Y: usize = PUB_Y + 1024;
pub const YS_Y: usize = XS_Y + 17 * 512;
pub const MD_Y: usize = YS_Y + 4 * 512;
pub const ONE_Y: usize = MD_Y + 4;

fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    assert_eq!(bytes.len() % 8, 0);
    bytes
        .chunks_exact(8)
        .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
}

fn round(a: &mut [u64; 25], rc: u64) {
    let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
    let mut b = [0; 25];
    for i in 0..25 {
        let d = c[(i + 4) % 5] ^ c[(i + 1) % 5].rotate_left(1);
        b[PI[i]] = (a[i] ^ d).rotate_left(RHO[i]);
    }
    for y in (0..25).step_by(5) {
        for x in 0..5 {
            a[y + x] = b[y + x] ^ (!b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
        }
    }
    a[0] ^= rc;
}

pub fn stream(q: &[u64], i: usize) -> u64 {
    match i {
        0..34875 => q[STREAM + i],
        34875 => 1,
        34883 => 1 << 63,
        _ => 0,
    }
}

pub fn x_cell(r: usize, l: usize) -> usize {
    assert!(r < 449 && l < 17);
    X + 512 * l + 60 + r
}

pub fn cell(seg: usize, lane: usize, row: usize) -> usize {
    assert!(row < ACTIVE && lane < 25 && seg < 6);
    (25 * seg + lane) * ROWS + row.min(ROWS - 1)
}

pub fn state(q: &[u64], seg: usize, row: usize) -> [u64; 25] {
    std::array::from_fn(|l| q[cell(seg, l, row)])
}

pub fn message(q: &[u64], r: usize, l: usize) -> u64 {
    match r {
        0..TRACE => stream(q, r * 17 + l),
        TRACE..2501 => q[x_cell(r - TRACE, l)],
        _ => 0,
    }
}

/// Write only the stream, signature, X and Keccak columns. Return the
/// pre-permutation states expected by the full 29/32 sponge reduction.
pub fn write(q: &mut [u64], packet: &format::Signed, vk: Digest, f: Digest) -> Vec<[u64; 25]> {
    assert_eq!(q.len(), WORDS);
    let blocks = rows::messages(packet, vk, f);
    for (i, w) in words(&blocks[..279000]).enumerate() {
        q[STREAM + i] = w;
    }
    let mut sig = Vec::new();
    format::put_sig(&mut sig, &packet.sig);
    assert_eq!(sig.len(), 597 * 8);
    for (i, w) in words(&sig).enumerate() {
        q[SIG + i] = w;
    }
    let mut inputs = Vec::with_capacity(ACTIVE);
    let mut a = [0; 25];
    for (r, block) in blocks.chunks_exact(136).enumerate() {
        if !(1..TRACE).contains(&r) && !(2452..2483).contains(&r) {
            a = [0; 25];
        }
        for (l, w) in words(block).enumerate() {
            if (TRACE..2501).contains(&r) {
                q[x_cell(r - TRACE, l)] = w;
            }
            assert_eq!(message(q, r, l), w);
            a[l] ^= w;
        }
        inputs.push(a);
        for (seg, constants) in RC.chunks_exact(4).enumerate() {
            for &rc in constants {
                round(&mut a, rc);
            }
            for (l, &w) in a.iter().enumerate() {
                q[cell(seg, l, r)] = w;
            }
        }
    }
    assert_eq!(inputs.len(), ROWS);
    assert_eq!(inputs[ROWS - 1], [0; 25]);
    inputs.resize(ACTIVE, inputs[ROWS - 1]);
    for (r, d) in [
        (2051, format::trace_digest(&packet.tr)),
        (2498, vk),
        (2499, packet.pi[8..40].try_into().unwrap()),
        (2500, packet.pi[40..72].try_into().unwrap()),
    ] {
        assert!(words(&d).eq(state(q, 5, r)[..4].iter().copied()));
    }
    inputs
}

pub fn moved(y: usize) -> Option<usize> {
    match y / PAGE {
        0..17 => Some(24 * PAGE + y),
        48..53 => Some(y - 7 * PAGE),
        _ => None,
    }
}

/// Committed pages are sparse. Read exactly the pages in TerminalPlacement,
/// packing 13 bit planes into the low bits of each 32-bit subfield limb.
pub fn place(q: &mut [u64], typed: &[u64]) {
    assert_eq!(q.len(), WORDS);
    assert!(typed.len() >= 53 * PAGE);
    for page in (0..17).chain(48..53) {
        let y = page * PAGE;
        let addr = moved(y).unwrap();
        q[addr..addr + PAGE].copy_from_slice(&typed[y..y + PAGE]);
    }
    for k in 0..PAGE / 2 {
        let mut packed = 0;
        for half in 0..2 {
            for j in 0..13 {
                let b = typed[(32 + j) * PAGE + 2 * k + half];
                assert!(b <= 1);
                packed |= b << (32 * half + j);
            }
        }
        q[BIT + k] = expand(packed);
    }
}

pub fn view(q: &[u64], public: &[u64], y: usize) -> u64 {
    match y {
        0..WORDS => {
            if (32..45).contains(&(y / PAGE)) {
                let i = y % PAGE;
                (contract(q[BIT + i / 2]) >> (32 * (i % 2) + y / PAGE - 32)) & 1
            } else {
                moved(y).map_or(0, |addr| q[addr])
            }
        }
        WORDS..SIG_Y => stream(q, y - WORDS),
        SIG_Y..PUB_Y => {
            if y - SIG_Y < 597 {
                q[SIG + y - SIG_Y]
            } else {
                0
            }
        }
        PUB_Y..XS_Y => public.get(y - PUB_Y).copied().unwrap_or(0),
        XS_Y..MD_Y => {
            let z = y - XS_Y;
            if !(60..509).contains(&(z % 512)) {
                return 0;
            }
            let r = z % 512 - 60;
            if y < YS_Y {
                q[x_cell(r, z / 512)]
            } else {
                q[cell(5, (y - YS_Y) / 512, TRACE + r)]
            }
        }
        MD_Y..ONE_Y => q[cell(5, y - MD_Y, 2051)],
        ONE_Y => 1,
        _ => 0,
    }
}

pub fn pack(q: &[u64]) -> Vec<u32> {
    assert_eq!(q.len(), WORDS);
    q.iter()
        .map(|&w| contract(w))
        .flat_map(|w| [w as u32, (w >> 32) as u32])
        .collect()
}
pub fn embed(q: &[u64]) -> Vec<u64> {
    assert_eq!(q.len(), WORDS);
    q.iter()
        .flat_map(|&x| {
            let w = contract(x);
            [expand(w & 0xffff_ffff), expand(w >> 32)]
        })
        .collect()
}
