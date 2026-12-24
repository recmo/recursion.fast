//! Logical 22-variable stack shared by both relations. No oracle queries,
//! signatures or proofs are created while computing these witness columns.
use crate::{
    checkpoint::Children,
    format::{self, Signed},
    keccak::{self, Digest},
    rows,
};
use keccak256::{PI, RC, RHO};
use primitives::field::{F64, F128 as E};
use r3typed::{
    circuit::{REC_BASE, Src},
    qbin,
    witness::{self, Aux},
};
use std::path::Path;

pub const HALF: usize = 1 << 21;
const N: usize = 1 << 17;
const STRIDE: usize = 4096;
const SPLIT: usize = 1596;
const X: usize = 1536 << 10;
const Y: usize = 96 << 12;

pub struct Witness {
    pub stack: Vec<F64>,
    pub header: Vec<u8>,
    pub z: [Vec<F64>; 2],
}

fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    assert_eq!(bytes.len() % 8, 0);
    bytes
        .chunks_exact(8)
        .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
}

/// Row 0 has a zero left child and the data root as right child.
/// Row N+i contains block i in its four left lanes.
fn tree(q: &mut [F64], xs: &[u8]) -> Digest {
    assert_eq!(xs.len(), 32 * N);
    let mut digests = vec![[0; 32]; 2 * N];
    for (i, b) in xs.chunks_exact(32).enumerate() {
        for (m, w) in words(b).enumerate() {
            q[m * 2 * N + N + i] = F64(w);
        }
        digests[N + i] = keccak::leaf_item(b.try_into().unwrap());
    }
    for i in (1..N).rev() {
        digests[i] = keccak::data_node(&digests[2 * i], &digests[2 * i + 1]);
    }
    for i in 0..N {
        for (m, w) in words(&digests[2 * i])
            .chain(words(&digests[2 * i + 1]))
            .enumerate()
        {
            q[m * 2 * N + i] = F64(w);
        }
    }
    digests[1]
}

fn absorb(buf: &mut Vec<u8>, data: &[u8]) -> Digest {
    buf.extend_from_slice(data);
    buf.push(1);
    buf.resize(buf.len().next_multiple_of(136), 0);
    *buf.last_mut().unwrap() |= 128;
    keccak::keccak256(data)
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

fn stream(copy: usize) -> usize {
    (10 + copy) << 15
}

fn sponge(q: &mut [F64], p: &Signed, vk: Digest, stmt: Digest, copy: usize) {
    let mut tr = vec![b'T'];
    for (query, answer) in &p.tr {
        tr.extend_from_slice(&(query.len() as u64).to_le_bytes());
        tr.extend_from_slice(query);
        tr.extend_from_slice(answer);
    }
    let mut blocks = Vec::with_capacity(2048 * 136);
    let msg = absorb(&mut blocks, &tr);
    let count = [1163, 1590][copy];
    assert_eq!(blocks.len(), 136 * count);
    for (i, w) in words(&blocks).enumerate() {
        q[stream(copy) + i] = F64(w);
    }
    let mut sig = Vec::new();
    format::put_sig(&mut sig, &p.sig);
    assert_eq!(sig.len(), 597 * 8);
    for (i, w) in words(&sig).enumerate() {
        q[stream(copy) + 28672 + i] = F64(w);
    }
    blocks.resize(SPLIT * 136, 0);
    let idx = p.sig.idx;
    let mut key = vec![b'K'];
    key.extend_from_slice(&idx.to_le_bytes());
    for (i, (digit, mut x)) in format::wots_digits(&msg)
        .into_iter()
        .zip(p.sig.ots.iter().copied())
        .enumerate()
    {
        for step in 0..3 {
            let mut input = [0; 43];
            input[0] = b'W';
            input[1..9].copy_from_slice(&idx.to_le_bytes());
            input[9] = i as u8;
            input[10] = step as u8;
            input[11..].copy_from_slice(&x);
            let next = absorb(&mut blocks, &input);
            if step >= digit {
                x = next;
            }
        }
        key.extend_from_slice(&x);
    }
    assert_eq!(blocks.len(), 1995 * 136);
    let mut cur = absorb(&mut blocks, &key);
    assert_eq!(blocks.len(), 2027 * 136);
    for (bit, sibling) in p.sig.path.iter().enumerate() {
        let (l, r) = if idx >> bit & 1 == 0 {
            (&cur, sibling)
        } else {
            (sibling, &cur)
        };
        cur = absorb(&mut blocks, &[b"M".as_slice(), l, r].concat());
    }
    assert_eq!(cur, vk);
    let node = |l: &[u8], r: &[u8]| [b"N".as_slice(), l, r].concat();
    if copy == 0 {
        let preimage = node(&p.pi[56..88], &p.pi[24..56]);
        assert_eq!(absorb(&mut blocks, &preimage), stmt);
        absorb(&mut blocks, &preimage);
    } else {
        let preimage = [b"L".as_slice(), &p.pi[24..56], &p.pi[16..24]].concat();
        assert_eq!(absorb(&mut blocks, &preimage), stmt);
        absorb(&mut blocks, &node(&p.pi[56..88], &stmt));
    }
    assert_eq!(blocks.len(), 2045 * 136);
    blocks.resize(2048 * 136, 0);
    let mut state = [0; 25];
    for (r, block) in blocks.chunks_exact(136).enumerate() {
        let k = 2048 * copy + r;
        if !(1..count).contains(&r) && !(1996..2027).contains(&r) {
            state = [0; 25];
        }
        for (l, w) in words(block).enumerate() {
            if r >= SPLIT {
                q[X + 1024 * l + 512 * copy + r - 1536] = F64(w);
            }
            state[l] ^= w;
        }
        // Three segments, each storing its input before eight rounds.
        for (m, chunk) in RC.chunks_exact(8).enumerate() {
            for (l, &w) in state.iter().enumerate() {
                q[(25 * m + l) * STRIDE + k] = F64(w);
            }
            for &rc in chunk {
                round(&mut state, rc);
            }
        }
        for (l, &w) in state.iter().enumerate() {
            q[Y + l * STRIDE + k] = F64(w);
        }
        for (at, d) in [(count - 1, msg), (2042, vk), (2043, stmt)] {
            if r == at {
                assert!(words(&d).eq(state[..4].iter().copied()));
            }
        }
    }
}

/// Convert the single-child matrix address into its two-child stack address.
/// The second Sflat half is identically zero for both projections.
pub fn address(copy: usize, src: Src, at: usize, y: usize) -> Option<usize> {
    match src {
        Src::Com => Some(((copy + 1) << 19) + y),
        Src::Sflat if at - REC_BASE >= 32768 => None,
        Src::Sflat | Src::Sigma => Some(stream(copy) + at - REC_BASE),
        Src::Ks if (Y..Y + 25 * STRIDE).contains(&at) => Some(at + 2048 * copy),
        Src::Ks if (X..X + 17 * 1024).contains(&at) => Some(at + 512 * copy),
        _ => panic!("unexpected source {src:?} at {at}"),
    }
}

fn project(
    q: &mut [F64],
    setup: &Path,
    stmt: Digest,
    vk: Digest,
    copy: usize,
    acc: &mut [u64; 90],
) -> (Vec<F64>, E) {
    let name = ["lvm6-q.bin", "lvm6-q-leaf.bin"][copy];
    let (_, mut loaded) = qbin::decode(&std::fs::read(setup.join(name)).unwrap()).unwrap();
    let c = &mut loaded.c;
    if let Some(bus) = &loaded.minibus {
        assert!(bus.seeds.is_empty() && bus.reads.is_empty());
    }
    let aux = Aux {
        bits: &loaded.bits,
        bout: &loaded.bout,
        csum: &loaded.csum,
        ..Aux::default()
    };
    let mut scratch = vec![F64::ZERO; REC_BASE + (1 << 16)];
    for reg in &c.regs {
        if matches!(reg.src, Src::Sflat | Src::Sigma | Src::Ks) {
            for i in 0..reg.len() {
                let at = reg.stack_idx(i);
                if let Some(dst) = address(copy, reg.src, at, reg.base + i) {
                    scratch[at] = q[dst];
                }
            }
        }
    }
    let mut public = vec![0; 105];
    public[1] = 1;
    for (i, w) in words(&stmt).chain(words(&vk)).enumerate() {
        public[7 + i] = w;
    }
    if copy == 0 {
        // Discover the public fold limbs on a temporary matrix, then
        // discard it. Only a checked witness of the original Q is returned.
        let pub_base = c.regs_of(Src::Pub).next().unwrap().base;
        let mut binds = Vec::new();
        for (i, e) in c.ents.iter().enumerate() {
            if (pub_base + 15..pub_base + 105).contains(&(e.y as usize)) {
                let v = c.ents[i - 2];
                assert_eq!((v.x, v.o, v.c), (e.x, 2, e.c));
                assert!(v.y < (1 << 19) && e.o == 2);
                binds.push((i, e.y, v.y));
            }
        }
        assert_eq!(binds.len(), 90);
        for &(i, _, v) in &binds {
            c.ents[i].y = v;
        }
        let tmp = witness::witness_full(c, &loaded.pow, aux, &mut scratch, &public).unwrap();
        for &(_, y, v) in &binds {
            public[y as usize - pub_base] = tmp.z[v as usize].0;
        }
        drop(tmp);
        for (i, y, _) in binds {
            c.ents[i].y = y;
        }
        acc.copy_from_slice(&public[15..]);
    }
    let w = witness::witness_full(c, &loaded.pow, aux, &mut scratch, &public).unwrap();
    assert!(w.checked);
    // Verify every materialized and every zero-filled alias against Q.
    for reg in &c.regs {
        if !matches!(reg.src, Src::Com | Src::Sflat | Src::Sigma | Src::Ks) {
            continue;
        }
        for i in 0..reg.len() {
            let y = reg.base + i;
            let dst = address(copy, reg.src, reg.stack_idx(i), y);
            if reg.src == Src::Com {
                assert!(y < 1 << 19);
                q[dst.unwrap()] = w.z[y];
            }
            assert_eq!(dst.map_or(F64::ZERO, |d| q[d]), w.z[y]);
        }
    }
    let pt: Vec<_> = acc.chunks_exact(2).map(|p| E::new(p[0], p[1])).collect();
    let value = c.phi_q_legacy(&pt[1..44]);
    (w.z, value)
}

pub fn build(children: &Children, vk: Digest, xs: &[u8], setup: &Path) -> Witness {
    let mut stack = vec![F64::ZERO; 2 * HALF];
    let (node, leaf) = stack.split_at_mut(HALF);
    let root = tree(leaf, xs);
    sponge(node, &children.pc, vk, children.c, 0);
    sponge(node, &children.pd, vk, children.d, 1);
    let mut acc = [0; 90];
    let (zc, fc) = project(node, setup, children.c, vk, 0, &mut acc);
    let (zd, fd) = project(node, setup, children.d, vk, 1, &mut acc);
    let selector = E::new(acc[0], acc[1]);
    let value = E::new(acc[88], acc[89]);
    assert_eq!((E::ONE + selector) * fc + selector * fd, value);
    let z = [zc, zd];
    assert!(node[98 << 14..].iter().all(|w| *w == F64::ZERO));
    let bytes: Vec<_> = acc.iter().flat_map(|w| w.to_le_bytes()).collect();
    let header = rows::header(
        vk,
        children.c,
        children.d,
        root,
        bytes.as_slice().try_into().unwrap(),
    );
    Witness { stack, header, z }
}
