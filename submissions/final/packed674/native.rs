// Fixed, public test-16steps oracle. This module is used only by native.sh.
use super::*;
use std::fs::{read, write};
use std::path::Path;

fn put_trace(out: &mut Vec<u8>, tr: &fs6::Trace) {
    for (q, d) in tr {
        out.extend_from_slice(&(q.len() as u64).to_le_bytes());
        out.extend_from_slice(q);
        out.extend_from_slice(d);
    }
}

pub fn seed(dir: &Path) {
    let oracle = oracle::Local::keyed(&[0x5a; 32]);
    let hdr = read(dir.join("header.bin")).unwrap();
    let raw = read(dir.join("stack.bin")).unwrap();
    assert_eq!(hdr.len(), 840);
    assert_eq!(raw.len(), 16 << 20);
    let stack = raw
        .chunks_exact(8)
        .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
        .collect::<Vec<_>>();
    let mut tr = Transcript::start(&oracle, &hdr).forbid(vec![16, 69, 261]);
    let start = tr.state();
    let commitment = commit(&oracle, &stack);
    let _bound = bind(&mut tr, commitment);
    let last = tr.state();
    assert_eq!(tr.pending(), 96);
    let (body, trace) = tr.finish();
    assert_eq!(body.len(), 136);
    assert_eq!(trace.len(), 32);
    assert_eq!(trace[1].1, start);
    assert_eq!(trace[31].1, last);
    let mut encoded = Vec::new();
    put_trace(&mut encoded, &trace);
    write(dir.join("seed.trace"), encoded).unwrap();
    write(dir.join("seed.body"), &body).unwrap();
    write(
        dir.join("seed.bin"),
        [start.as_slice(), &last, &body[40..]].concat(),
    )
    .unwrap();
}

fn get_trace(mut raw: &[u8]) -> fs6::Trace {
    let mut trace = Vec::new();
    while !raw.is_empty() {
        let n = usize::try_from(u64::from_le_bytes(raw[..8].try_into().unwrap())).unwrap();
        assert!(n <= 1 << 20);
        trace.push((
            raw[8..8 + n].to_vec(),
            raw[8 + n..40 + n].try_into().unwrap(),
        ));
        raw = &raw[40 + n..];
    }
    trace
}

// Reproduce the front's oracle chain and recover the same live Transcript
// that the packed opening will continue. Only G/D/B transcript queries
// occur here. Merkle paths follow later in the opening.
fn resume<'a>(
    o: &'a dyn Oracle,
    hdr: &[u8],
    seed: &[u8],
    front: &[u8],
    seed_trace: &fs6::Trace,
    front_trace: &fs6::Trace,
) -> Transcript<'a> {
    let mut tr = Transcript::start(o, hdr).forbid(vec![16, 69, 261]);
    assert_eq!(seed_trace.len(), 32);
    assert_eq!(front_trace.len(), 169); // Two header hashes, 181 minus B/G/D(12).
    assert_eq!(seed_trace[..2], front_trace[..2]);
    assert_eq!(seed_trace[1].1, tr.state());
    let messages = [seed, front].concat();
    let mut rest = messages.as_slice();
    for (q, d) in seed_trace[2..].iter().chain(&front_trace[2..]) {
        assert_eq!(&q[..32], tr.state());
        rest = rest
            .strip_prefix(&q[32..])
            .expect("message differs from oracle query");
        tr.absorb(&q[32..]);
        tr.bind();
        assert_eq!(&tr.state(), d);
    }
    assert_eq!(rest.len(), 31 * 16);
    tr.absorb(rest);
    tr
}

pub fn finish_front(dir: &Path) {
    let oracle = oracle::Local::keyed(&[0x5a; 32]);
    let hdr = read(dir.join("header.bin")).unwrap();
    let seed = read(dir.join("seed.body")).unwrap();
    let front = read(dir.join("front.body")).unwrap();
    let seed_trace = get_trace(&read(dir.join("seed.trace")).unwrap());
    let front_trace = get_trace(&read(dir.join("front.trace")).unwrap());
    let mut tr = resume(&oracle, &hdr, &seed, &front, &seed_trace, &front_trace);
    assert_eq!(
        tr.state().as_slice(),
        read(dir.join("front.state")).unwrap()
    );
    tr.bind();
    // Lvm6.Params17BS.batchT at logCapBits = 120.
    tr.ground_t(1350901668993603);
    tr.draws(12);
    let st = tr.state();
    let (body, trace) = tr.finish();
    assert_eq!(trace.len(), 32 + 181);
    assert_eq!(body.len(), seed.len() + 7256 - 840);
    let logical = [hdr.as_slice(), &body[seed.len()..]].concat();
    let packed = front::pack(&logical).expect("invalid nonce or layout");
    let mut encoded = Vec::new();
    put_trace(&mut encoded, &trace);
    write(dir.join("prefix.pi"), [packed, seed].concat()).unwrap();
    write(dir.join("prefix.trace"), encoded).unwrap();
    write(dir.join("prefix.state"), st).unwrap();
    eprintln!(
        "{} front and seed queries replayed, {} logical bytes",
        trace.len(),
        logical.len()
    );
}

struct Input<'a>(&'a [u8]);
impl Input<'_> {
    fn number(&mut self) -> usize {
        let (lo, rest) = self.0.split_at(8);
        self.0 = rest;
        usize::from_le_bytes(lo.try_into().unwrap())
    }
    fn scalar(&mut self) -> E {
        E::new(self.number() as u64, self.number() as u64)
    }
    fn vector(&mut self, limit: usize) -> Vec<E> {
        let len = self.number();
        assert!(len <= limit);
        (0..len).map(|_| self.scalar()).collect()
    }
}
fn eq_table(pt: &[E], scale: E) -> Vec<E> {
    let mut v = vec![scale];
    for &r in pt {
        let n = v.len();
        v.resize(2 * n, E::ZERO);
        for j in 0..n {
            v[n + j] = v[j] * r;
            let x = v[n + j];
            v[j] += x;
        }
    }
    v
}
fn weights(buf: &[u8], state: Digest) -> (Vec<E>, E) {
    assert_eq!(&buf[..32], state);
    let mut data = Input(&buf[32..]);
    let target = data.scalar();
    let bits = data.number();
    assert!(bits <= 21);
    let (np, nl, nr) = (data.number(), data.number(), data.number());
    let mut w = vec![E::ZERO; 1 << 21];
    for _ in 0..np {
        let off = data.number();
        let scale = data.scalar();
        let pt = data.vector(21);
        let len = 1 << pt.len();
        assert_eq!(off % len, 0);
        for (x, y) in w[off..off + len].iter_mut().zip(eq_table(&pt, scale)) {
            *x += y;
        }
    }
    for _ in 0..nl {
        let idx = data.number();
        let scale = data.scalar();
        let low = data.vector(1 << bits);
        let gamma = data.vector(1 << bits);
        assert_eq!(low.len() * gamma.len(), 1 << bits);
        let off = idx << bits;
        let dst = &mut w[off..off + (1 << bits)];
        for (block, g) in dst.chunks_exact_mut(low.len()).zip(gamma) {
            if g == E::ZERO {
                continue;
            }
            let col = g * scale;
            for (x, &y) in block.iter_mut().zip(&low) {
                *x += col * y;
            }
        }
    }
    for _ in 0..nr {
        let off = data.number();
        let map: [E; 128] = std::array::from_fn(|_| data.scalar());
        let pt = data.vector(21);
        let len = 1 << pt.len();
        assert_eq!(off % len, 0);
        for (x, v) in w[off..off + len].iter_mut().zip(eq_table(&pt, E::ONE)) {
            let mut raw = v.c0 as u128 | (v.c1 as u128) << 64;
            while raw != 0 {
                *x += map[raw.trailing_zeros() as usize];
                raw &= raw - 1;
            }
        }
    }
    assert!(data.0.is_empty());
    (w, target)
}

pub fn prove_native(dir: &Path) {
    let oracle = oracle::Local::keyed(&[0x5a; 32]);
    let hdr = read(dir.join("header.bin")).unwrap();
    let raw = read(dir.join("stack.bin")).unwrap();
    let stack = raw
        .chunks_exact(8)
        .map(|v| u64::from_le_bytes(v.try_into().unwrap()))
        .collect::<Vec<_>>();
    let state: Digest = read(dir.join("prefix.state")).unwrap().try_into().unwrap();
    let (w, t) = weights(&read(dir.join("terms.bin")).unwrap(), state);
    assert_eq!(stack.len(), w.len());
    let actual = stack
        .iter()
        .zip(&w)
        .fold(E::ZERO, |z, (&x, &y)| z + E::from(F64(x)) * y);
    assert_eq!(actual, t, "native terms disagree with stack");
    eprintln!("native batch equals direct evaluation {:?}", t);
    let prefix = read(dir.join("prefix.pi")).unwrap();
    let mut trace = get_trace(&read(dir.join("prefix.trace")).unwrap());
    assert_eq!(trace.len(), 213);
    let mut tr = Transcript::start(&oracle, &hdr).forbid(vec![16, 69, 261]);
    let bound = bind(&mut tr, commit(&oracle, &stack));
    assert_eq!(tr.state(), trace[31].1);
    let initial = (bound.commitment.tree.nodes[1], bound.samples.clone());
    for (q, d) in &trace[32..] {
        assert_eq!(&q[..32], tr.state());
        tr.absorb(&q[32 + tr.pending()..]);
        tr.bind();
        assert_eq!(tr.state(), *d);
    }
    assert_eq!(tr.state(), state);
    let start = tr.body_len();
    assert_eq!(start, 136 + 7256 - 840);
    let sizes = open(&mut tr, bound, &w, t);
    let body = tr.finish().0;
    assert_eq!(&body[..136], &prefix[6224..]);
    assert_eq!(
        front::pack(&[hdr.as_slice(), &body[136..start]].concat()).unwrap(),
        &prefix[..6224]
    );
    let interleaved = [prefix.as_slice(), &body[start..]].concat();
    let pi = wire::paths_last(&interleaved, sizes, wire::FRONT);
    let capture = signed::Capture(&oracle, std::sync::Mutex::new(vec![]));
    let rd = Reader {
        o: &capture,
        body: &pi[wire::FRONT + wire::SEED..],
        state,
        pending: vec![],
    };
    read_opening(rd, initial, &w, t).expect("native proof replay");
    trace.extend(capture.1.into_inner().unwrap());
    let mut encoded = Vec::new();
    put_trace(&mut encoded, &trace);
    write(dir.join("native.pi"), &pi).unwrap();
    write(dir.join("native.trace"), encoded).unwrap();
    eprintln!(
        "native proof {} bytes and {} verifier queries",
        pi.len(),
        trace.len()
    );
}
