//! Physical joint sponge witness for the 21-bit subfield stack.
//! The caller owns the typed columns. Only occupied sponge, stream, X
//! and signature cells are overwritten, including when a value is zero.
use crate::{format, rows};
use keccak256::{PI, RC, RHO};
use verifier::subdomain::{contract, expand};

pub const WORDS: usize = 1 << 20;
const STRIDE: usize = 1 << 12;
const ACTIVE: usize = 29 * 128;
const A: usize = 29 << 15;
const B: usize = 30 << 15;
const SIG: usize = 479 << 11;
const X: usize = 992 << 10;
const TRACE: usize = 2752;

fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    assert_eq!(bytes.len() % 8, 0);
    bytes.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap()))
}

fn round(a: &mut [u64; 25], rc: u64) {
    let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x+5] ^ a[x+10] ^ a[x+15] ^ a[x+20]);
    let mut b = [0; 25];
    for i in 0..25 {
        let d = c[(i+4)%5] ^ c[(i+1)%5].rotate_left(1);
        b[PI[i]] = (a[i] ^ d).rotate_left(RHO[i]);
    }
    for y in (0..25).step_by(5) {
        for x in 0..5 {
            a[y+x] = b[y+x] ^ (!b[y+(x+1)%5] & b[y+(x+2)%5]);
        }
    }
    a[0] ^= rc;
}

fn stream(q: &mut [u64], offset: usize, tr: &[(Vec<u8>, [u8; 32])], blocks: usize) {
    let mut bytes = Vec::with_capacity(136 * blocks);
    bytes.push(b'T');
    for (query, answer) in tr {
        bytes.extend_from_slice(&(query.len() as u64).to_le_bytes());
        bytes.extend_from_slice(query);
        bytes.extend_from_slice(answer);
    }
    assert_eq!(bytes.len() / 136 + 1, blocks);
    bytes.push(1);
    bytes.resize(136 * blocks, 0);
    *bytes.last_mut().unwrap() |= 128;
    for (j, w) in words(&bytes).enumerate() {
        q[offset+j] = w;
    }
}

/// Read the concatenation without the first stream's padding or the
/// second stream's initial T byte. The first stream ends on a word boundary.
fn message(q: &[u64], row: usize, lane: usize) -> u64 {
    if row >= 3202 {
        return 0;
    }
    if row >= TRACE {
        return q[x_cell(row, lane)];
    }
    let i = row * 17 + lane;
    match i {
        0..19758 => q[A+i],
        19758..46782 => {
            let at = B + i - 19758;
            (q[at] >> 8) | (q[at+1] << 56)
        }
        46782..46784 => q[A + i - 27013],
        _ => unreachable!(),
    }
}

// The two extra statement messages use the last two X aliases of copy 1.
pub fn x_cell(row: usize, lane: usize) -> usize {
    let j = if row < 3200 { 60 + row - TRACE } else { 1019 + row - 3200 };
    X + lane*1024 + j
}

fn pad_one(blocks: &mut Vec<u8>, msg: &[u8]) {
    assert!(msg.len() < 136);
    blocks.extend_from_slice(msg);
    blocks.push(1);
    blocks.resize(blocks.len().next_multiple_of(136), 0);
    *blocks.last_mut().unwrap() |= 128;
}

/// Fill the columns on the unpacked physical stack. Header order is
/// vk, previous statement, fresh root, fresh block count.
pub fn write(q: &mut [u64], packet: &format::Signed, header: &[u8;104]) -> Vec<[u64;25]> {
    assert_eq!(q.len(), WORDS);
    let vk = header[..32].try_into().unwrap();
    let previous = header[32..64].try_into().unwrap();
    let root = header[64..96].try_into().unwrap();
    let n = u64::from_le_bytes(header[96..].try_into().unwrap());
    let mut blocks = rows::messages(packet, vk, previous, root, n);
    let leaf = crate::keccak::leaf_stmt(&root, n);
    pad_one(&mut blocks, &[b"L".as_slice(), &root, &n.to_le_bytes()].concat());
    pad_one(&mut blocks, &[b"N".as_slice(), &[0;32], &leaf].concat());
    blocks.resize(ACTIVE * 136, 0);
    stream(q, A, &packet.tr[..886], 1163);
    stream(q, B, &packet.tr[886..], 1590);
    let mut sig = Vec::new();
    format::put_sig(&mut sig, &packet.sig);
    assert_eq!(sig.len(), 597 * 8);
    for (j, value) in words(&sig).enumerate() {
        q[SIG+j] = value;
    }
    let mut inputs = Vec::with_capacity(ACTIVE);
    let mut state = [0; 25];
    for r in 0..ACTIVE {
        if !(1..TRACE).contains(&r) && !(3152..3183).contains(&r) {
            state = [0; 25];
        }
        for (l, value) in words(&blocks[136*r..136*(r+1)]).enumerate() {
            if (TRACE..3202).contains(&r) {
                q[x_cell(r,l)] = value;
            }
            let m = message(q, r, l);
            assert_eq!(m, value, "bad virtual message at ({r}, {l})");
            state[l] ^= m;
        }
        inputs.push(state);
        for (seg, constants) in RC.chunks_exact(4).enumerate() {
            for &rc in constants {
                round(&mut state, rc);
            }
            for (lane, &word) in state.iter().enumerate() {
                q[STRIDE*(25*seg + lane) + r] = word;
            }
        }
    }
    for (r, digest) in [(3198, vk), (3199, previous), (3200, leaf)] {
        for (lane, w) in words(&digest).enumerate() {
            assert_eq!(q[STRIDE*(125 + lane) + r], w);
        }
    }
    inputs
}

/// Each physical word is represented by two low-subfield values.
pub fn embed(q: &[u64]) -> Vec<u64> {
    assert_eq!(q.len(), WORDS);
    q.iter().map(|&w| contract(w)).flat_map(|v| [expand(v & 0xffff_ffff), expand(v >> 32)]).collect()
}
