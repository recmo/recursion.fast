//! Terminal typed witness. The same sparse matrix drives assignment and
//! the final check on values read back through the physical placement.
use super::stack::{self, MD_Y, ONE_Y, PUB_Y, WORDS};
use primitives::field::{F64 as K, F128 as E};

const Y: usize = WORDS * 2;
const X: usize = WORDS;
const CHECKSUM: usize = Y;
#[derive(Clone, Copy, Default)]
pub struct Term {
    pub y: u32,
    pub o: u8,
    pub c: E,
}
#[derive(Clone, Copy)]
struct Bits {
    src: usize,
    dest: usize,
    len: usize,
}
pub struct Matrix {
    pub start: Vec<usize>,
    pub terms: Vec<Term>,
    bits: Vec<Bits>,
}
fn word(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}
/// Expand the setup blob and preserve the original order of every row.
/// Read only generated setup data. The solver independently evaluates
/// every constraint after placement.
pub fn unpack(bytes: &[u8]) -> Vec<u8> {
    assert_eq!(&bytes[..8], b"UniTy002");
    let n = word(&bytes[8..]) as usize;
    let m = word(&bytes[16..]) as usize;
    assert!(matches!(n, 2104722 | 1988475));
    assert_eq!(m, 3312);
    let end = 24 * (1 + n + m);
    let at = 24 * (1 + m);
    let mut out = Vec::with_capacity(end);
    out.extend_from_slice(b"UniTy001");
    out.extend_from_slice(&bytes[8..at]);
    let nc = word(&bytes[at..]) as usize;
    assert!(nc <= 256);
    let (coeff, body) = bytes[at + 8..].split_at(nc * 16);
    let (moves, mut body) = body.split_at(254 * 8);
    let delta = |idx: u8| word(&moves[8 * idx as usize..]);
    let mut key = 0u64;
    while let Some((&tag, rest)) = body.split_first() {
        body = rest;
        let (d, count) = match tag {
            254 => {
                let v = delta(body[0]);
                let count = u32::from_le_bytes(body[1..5].try_into().unwrap()) as usize;
                body = &body[5..];
                (v, count)
            }
            255 => {
                let mut b = [0; 8];
                b[..7].copy_from_slice(&body[..7]);
                body = &body[7..];
                (u64::from_le_bytes(b), 1)
            }
            _ => (delta(tag), 1),
        };
        assert!(count <= (end - out.len()) / 24);
        let i = (d & 255) as usize * 16;
        for _ in 0..count {
            key = (key + (d >> 8)) & ((1 << 43) - 1);
            out.extend_from_slice(&key.to_le_bytes());
            out.extend_from_slice(&coeff[i..i + 16]);
        }
    }
    assert_eq!(out.len(), end);
    out
}

impl Matrix {
    pub fn decode(bytes: &[u8]) -> Self {
        Self::decode_terms(bytes, 2104722)
    }

    pub fn decode_terms(bytes: &[u8], expected: usize) -> Self {
        let expanded;
        let bytes = if bytes.starts_with(b"UniTy002") {
            expanded = unpack(bytes);
            &expanded[..]
        } else {
            bytes
        };
        assert_eq!(&bytes[..8], b"UniTy001");
        let n = word(&bytes[8..]) as usize;
        let m = word(&bytes[16..]) as usize;
        assert_eq!(n, expected);
        assert!(m < 16384);
        assert_eq!(bytes.len(), 24 * (1 + n + m));
        let (aux, data) = bytes[24..].split_at(24 * m);
        let mut bits: Vec<_> = aux
            .chunks_exact(24)
            .map(|p| {
                let b = Bits {
                    src: word(p) as usize,
                    dest: word(&p[8..]) as usize,
                    len: word(&p[16..]) as usize,
                };
                assert!(b.src <= Y && b.len <= 64 && b.dest + b.len <= WORDS);
                b
            })
            .collect();
        assert_eq!(bits.iter().map(|b| b.len).sum::<usize>(), 209632);
        // Position projections in the opening use all 128 bits of each
        // draw. The link's two posSpecs4 lanes have the same sources,
        // ordered by (level, lane, draw) instead of (level, draw, lane).
        assert_eq!(bits.len(), 3312);
        let mut pos = bits.len() - 20;
        for (off, n) in [(0, 6), (1024, 4)] {
            for j in 0..n {
                for lane in 0..2 {
                    let src = bits[pos + lane * n + j].src;
                    bits.push(Bits {
                        src,
                        dest: (49 << 14) + off + 128 * j + 64 * lane,
                        len: 64,
                    });
                }
            }
            pos += 2 * n;
        }
        let mut start = vec![0; X + 1];
        for p in data.chunks_exact(24) {
            start[1 + ((word(p) as usize >> 2) % X)] += 1;
        }
        for i in 0..X {
            start[i + 1] += start[i];
        }
        let mut head = start.clone();
        let mut terms = vec![Term::default(); n];
        for p in data.chunks_exact(24) {
            let k = word(p) as usize;
            let x = k >> 2 & (X - 1);
            let y = k >> 22;
            assert!(y <= ONE_Y);
            terms[head[x]] = Term {
                y: y as u32,
                o: (k & 3) as u8,
                c: E::new(word(&p[8..]), word(&p[16..])),
            };
            head[x] += 1;
        }
        Self { start, terms, bits }
    }
    pub fn row(&self, x: usize) -> &[Term] {
        &self.terms[self.start[x]..self.start[x + 1]]
    }

    pub fn violations(&self, z: &[u64]) -> Vec<usize> {
        (0..X)
            .filter(|&x| {
                let mut s = [E::ZERO; 4];
                for t in self.row(x) {
                    s[t.o as usize] += t.c.mul_base(K(z[t.y as usize]));
                }
                s[0] * s[1] + s[2] + s[3] != E::ZERO
            })
            .collect()
    }
}

fn div(x: K, y: K) -> K {
    assert_ne!(y, K::ZERO);
    if y == K::ONE { x } else { x * y.inv() }
}

// A twin row defines two K cells in the two coordinates of E. A scalar
// row defines one. Never choose an arbitrary value for a dependent pair.
fn solve(row: &[Term], z: &[u64], known: &[bool]) -> Option<[(usize, u64); 2]> {
    if let [a, b] = row {
        if a.o == 0 && b.o == 1 && a.c != E::ZERO && b.c != E::ZERO {
            let (g, y) = (a.y as usize, b.y as usize);
            if known[g] && z[g] != 0 && !known[y] {
                return Some([(y, 0), (Y, 0)]);
            }
        }
    }
    let mut lhs = [E::ZERO; 3];
    let mut ys = [Y; 2];
    let mut cs = [E::ZERO; 2];
    for t in row {
        let y = t.y as usize;
        if known[y] {
            lhs[(t.o as usize).min(2)] += t.c.mul_base(K(z[y]));
        } else {
            if t.o < 2 {
                return None;
            }
            let k = if ys[0] == Y || ys[0] == y { 0 } else { 1 };
            if ys[k] != Y && ys[k] != y {
                return None;
            }
            ys[k] = y;
            cs[k] += t.c;
        }
    }
    if ys[0] == Y {
        return None;
    }
    let val = lhs[0] * lhs[1] + lhs[2];
    let [a, b] = cs;
    if ys[1] == Y {
        let x = if a.c0 != 0 {
            div(K(val.c0), K(a.c0))
        } else if a.c1 != 0 {
            div(K(val.c1), K(a.c1))
        } else {
            return None;
        };
        if a.mul_base(x) != val {
            return None;
        }
        return Some([(ys[0], x.0), (Y, 0)]);
    }
    let det = K(a.c0) * K(b.c1) + K(a.c1) * K(b.c0);
    if det.is_zero() {
        return None;
    }
    let x = div(K(val.c0) * K(b.c1) + K(val.c1) * K(b.c0), det);
    let y = div(K(a.c0) * K(val.c1) + K(a.c1) * K(val.c0), det);
    Some([(ys[0], x.0), (ys[1], y.0)])
}

impl Matrix {
    fn assign(&self, z: &mut [u64]) {
        let mut known = vec![false; Y];
        known[WORDS..].fill(true);
        known[PUB_Y + 15..PUB_Y + 105].fill(false);
        let mut waiting = vec![Vec::<u32>::new(); Y];
        let mut jobs = Vec::new();
        for x in 0..X {
            if self.start[x] != self.start[x + 1] {
                jobs.push(x as u32);
            }
        }
        let checksum = z[MD_Y..MD_Y + 4]
            .iter()
            .map(|&word| (0..32).map(|k| 3 - ((word >> (2 * k)) & 3)).sum::<u64>())
            .sum::<u64>();
        for i in 0..self.bits.len() {
            jobs.push((X + i) as u32);
        }
        let mut new = Vec::with_capacity(64);
        while let Some(job) = jobs.pop() {
            let j = job as usize;
            if j >= X {
                let b = self.bits[j - X];
                let v = if b.src == CHECKSUM {
                    checksum
                } else if known[b.src] {
                    z[b.src]
                } else {
                    waiting[b.src].push(job);
                    continue;
                };
                for i in 0..b.len {
                    new.push((b.dest + i, v >> i & 1));
                }
            } else {
                let row = self.row(j);
                if let Some(pair) = solve(row, z, &known) {
                    new.extend(pair.into_iter().filter(|x| x.0 != Y));
                } else {
                    for t in row {
                        let y = t.y as usize;
                        if !known[y] && waiting[y].last() != Some(&job) {
                            waiting[y].push(job);
                        }
                    }
                    continue;
                }
            }
            for (y, v) in new.drain(..) {
                if known[y] {
                    assert_eq!(z[y], v, "conflicting definition of y={y}");
                    continue;
                }
                known[y] = true;
                z[y] = v;
                jobs.append(&mut waiting[y]);
            }
        }
        let missing: Vec<_> = (0..Y).filter(|&y| !waiting[y].is_empty()).collect();
        assert!(
            missing.is_empty(),
            "{} unresolved cells, first {:?}",
            missing.len(),
            &missing[..missing.len().min(12)]
        );
    }
}

pub struct Witness {
    pub public: Vec<u64>,
    pub z: Vec<u64>,
}

impl Matrix {
    /// Recover the 90 outgoing accumulator limbs together with the private
    /// cells. Place and read back every committed address before checking Q.
    /// This also catches an incorrect alias or an overlapping bit plane.
    pub fn build(&self, q: &mut [u64], pi: &[u8]) -> Result<Witness, Vec<usize>> {
        assert_eq!(pi.len(), 166408);
        let mut public = vec![0; 105];
        public[0] = u64::from_le_bytes(*b"Slvm6\0\0\x03");
        public[1] = 1;
        public[2] = 1 << 17;
        for (i, p) in [&pi[168..200], &pi[8..40], &pi[72..104]]
            .into_iter()
            .enumerate()
        {
            for (j, w) in p.chunks_exact(8).enumerate() {
                public[3 + 4 * i + j] = word(w);
            }
        }
        let mut z = vec![0; Y];
        for y in WORDS..=ONE_Y {
            z[y] = stack::view(q, &public, y);
        }
        self.assign(&mut z);
        public[15..].copy_from_slice(&z[PUB_Y + 15..PUB_Y + 105]);
        stack::place(q, &z[..WORDS]);
        for y in 0..=ONE_Y {
            assert_eq!(z[y], stack::view(q, &public, y), "terminal placement y={y}");
        }
        let bad = self.violations(&z);
        if bad.is_empty() {
            Ok(Witness { public, z })
        } else {
            Err(bad)
        }
    }
}
