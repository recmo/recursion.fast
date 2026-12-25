//! Six segments of four rounds each. Meet the inverse of the last chi
//! at the third round, then reduce the first two forward layers.
use super::stack::{ACTIVE, state};
use keccak256::{PI, RC, RHO};
use primitives::{field::F128 as E, multilinear::eq_table, transcript::ProverState};
use std::array::from_fn;
use verifier::keccak::linear_transpose;

type State = [u64; 25];
type Row = [E; 5];
const ZERO: Row = [E::ZERO; 5];
const U: usize = 5 * 64;
const N: usize = 1 << 15;

pub struct Claim {
    pub point: Vec<E>,
    pub weights: Vec<E>,
    pub value: E,
}

// Index by reverse step. Layer zero is the final state with iota removed.
// All unrepresented segment and instance indices stay zero.
fn layers(inputs: &[State], q: &[u64]) -> [Vec<State>; 4] {
    let mut l: [Vec<State>; 4] = from_fn(|_| vec![[0; 25]; N]);
    for m in 0..6 {
        for r in 0..ACTIVE {
            let i = m * 4096 + r;
            let mut a = if m == 0 {
                inputs[r]
            } else {
                state(q, m - 1, r)
            };
            for j in 0..4 {
                let c: [u64; 5] = from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
                let mut b = [0; 25];
                for k in 0..25 {
                    b[PI[k]] =
                        (a[k] ^ c[(k + 4) % 5] ^ c[(k + 1) % 5].rotate_left(1)).rotate_left(RHO[k]);
                }
                if j < 3 {
                    l[3 - j][i] = b;
                }
                for y in (0..25).step_by(5) {
                    for x in 0..5 {
                        a[y + x] = b[y + x] ^ (!b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
                    }
                }
                if j == 3 {
                    l[0][i] = a;
                }
                a[0] ^= RC[4 * m + j];
            }
            assert_eq!(a, state(q, m, r));
        }
    }
    l
}

fn iota(step: usize, point: &[E], weights: &[E]) -> E {
    let r = eq_table(&point[..12])[..ACTIVE].iter().copied().sum::<E>();
    let m = eq_table(&point[12..]);
    r * (0..6)
        .map(|k| {
            let c = RC[4 * k + 3 - step];
            m[k] * (0..64)
                .filter(|z| c >> z & 1 != 0)
                .map(|z| weights[z])
                .sum::<E>()
        })
        .sum::<E>()
}

fn index(u: usize, x: usize) -> usize {
    (5 * (u / 64) + x) * 64 + u % 64
}
fn outer(yz: &[E], x: &[E]) -> Vec<Row> {
    yz.iter().map(|&s| from_fn(|j| x[j] * s)).collect()
}
fn flat(rows: &[Row]) -> Vec<E> {
    let mut v = vec![E::ZERO; 1600];
    for u in 0..U {
        for x in 0..5 {
            v[index(u, x)] = rows[u][x];
        }
    }
    v
}

fn fold(v: &mut Vec<Row>, width: usize, t: E) {
    let len = v.len() / 2;
    for i in 0..len {
        let j = i + i / width * width;
        v[i] = from_fn(|x| v[j][x] + t * (v[j][x] + v[j + width][x]));
    }
    v.truncate(len);
}

// For the first few rounds compute partial multilinear evaluations directly
// from packed bits. Materialize the dense table only after a 16-fold reduction.
struct Table<'a> {
    packed: &'a [State],
    dense: Vec<Row>,
}
impl<'a> Table<'a> {
    fn new(packed: &'a [State]) -> Self {
        Self {
            packed,
            dense: vec![],
        }
    }
    #[inline(always)]
    fn row(&self, i: usize, u: usize, eq: &[E]) -> Row {
        if !self.dense.is_empty() {
            return self.dense[i * U + u];
        }
        let mut v = ZERO;
        let y = 5 * (u / 64);
        for (a, &w) in self.packed[i * eq.len()..].iter().zip(eq) {
            for x in 0..5 {
                if a[y + x] >> (u % 64) & 1 != 0 {
                    v[x] += w
                }
            }
        }
        v
    }
    fn bind(&mut self, point: &[E]) {
        if point.len() == 4 {
            let eq = eq_table(point);
            let mut v = vec![ZERO; N / 16 * U];
            parallel::chunks_mut(&mut v, U, |i, rows| {
                for (u, row) in rows.iter_mut().enumerate() {
                    *row = self.row(i, u, &eq);
                }
            });
            self.dense = v;
        } else if point.len() > 4 {
            fold(&mut self.dense, U, *point.last().unwrap());
        }
    }
}

// Add either forward chi or its cubic inverse over the line from a to b.
// Instance rounds use constant weights, lane rounds interpolate them too.
#[inline(always)]
fn add<const INV: bool, const LOCAL: bool>(h: &mut Row, a: Row, b: Row, w: Row, v: Row) {
    let d: Row = from_fn(|x| a[x] + b[x]);
    for x in 0..5 {
        let k = if INV { (x + 2) % 5 } else { x };
        let (y, z) = ((k + 1) % 5, (k + 2) % 5);
        let mut p = [
            a[k] + (E::ONE + a[y]) * a[z],
            d[k] + (E::ONE + a[y]) * d[z] + d[y] * a[z],
            d[y] * d[z],
            E::ZERO,
        ];
        if INV {
            let y = (x + 1) % 5;
            let s = E::ONE + a[y];
            p = [
                a[x] + s * p[0],
                d[x] + s * p[1] + d[y] * p[0],
                s * p[2] + d[y] * p[1],
                d[y] * p[2],
            ];
        }
        for j in 0..if INV { 4 } else { 3 } {
            h[j] += w[x] * p[j];
            if LOCAL {
                h[j + 1] += (w[x] + v[x]) * p[j];
            }
        }
    }
}

fn round(ps: &mut ProverState, claim: &mut E, h: &[E], r: Option<E>, grind: u32) -> E {
    let rest = h[1..].iter().copied().sum::<E>();
    if let Some(q) = r {
        assert_eq!(*claim, h[0] + q * rest);
        ps.add_scalars(&h[1..]);
    } else {
        assert_eq!(*claim, rest);
        ps.add_scalars(&h[..1]);
        ps.add_scalars(&h[2..]);
    }
    let t = E::from_limbs(ps.chain().unwrap().ground_t(1u64 << (64 - grind)));
    *claim = eval(h, t);
    t
}
fn eval(h: &[E], t: E) -> E {
    h.iter().rev().fold(E::ZERO, |z, &c| z * t + c)
}

fn layer<const TOP: bool>(
    ps: &mut ProverState,
    step: usize,
    c: Claim,
    l: &[Vec<State>; 4],
    mut wb: Vec<Row>,
) -> (Claim, Option<Claim>) {
    let mut claim = c.value + iota(step, &c.point, &c.weights);
    let mut wf: Vec<Row> = (0..U)
        .map(|u| from_fn(|x| c.weights[index(u, x)]))
        .collect();
    let mut a = Table::new(&l[step]);
    let mut b = Table::new(&l[0]);
    let mut point = Vec::new();
    for i in 0..15 {
        let tail = eq_table(&c.point[i + 1..]);
        let eq = if i < 4 { eq_table(&point) } else { vec![] };
        // Each instance pair contributes independently. Addition in E
        // is XOR, so worker scheduling cannot change the transcript.
        let h = parallel::fold_reduce(
            tail.len(),
            || ZERO,
            |h, j| {
                let s = tail[j];
                let mut inner = ZERO;
                for u in 0..U {
                    add::<false, false>(
                        &mut inner,
                        a.row(2 * j, u, &eq),
                        a.row(2 * j + 1, u, &eq),
                        wf[u],
                        ZERO,
                    );
                    if TOP {
                        add::<true, false>(
                            &mut inner,
                            b.row(2 * j, u, &eq),
                            b.row(2 * j + 1, u, &eq),
                            wb[u],
                            ZERO,
                        );
                    }
                }
                for k in 0..4 {
                    h[k] += s * inner[k];
                }
            },
            |x, y| from_fn(|k| x[k] + y[k]),
        );
        point.push(round(
            ps,
            &mut claim,
            &h[..if TOP { 4 } else { 3 }],
            Some(c.point[i]),
            2,
        ));
        a.bind(&point);
        if TOP {
            b.bind(&point);
        }
    }
    let mut a = a.dense;
    let mut b = b.dense;
    a.resize(512, ZERO);
    wf.resize(512, ZERO);
    if TOP {
        b.resize(512, ZERO);
    }
    let mut local = vec![];
    for _ in 0..9 {
        let mut h = ZERO;
        for i in (0..a.len()).step_by(2) {
            add::<false, true>(&mut h, a[i], a[i + 1], wf[i], wf[i + 1]);
            if TOP {
                add::<true, true>(&mut h, b[i], b[i + 1], wb[i], wb[i + 1]);
            }
        }
        let t = round(
            ps,
            &mut claim,
            &h[..if TOP { 5 } else { 4 }],
            None,
            if TOP { 3 } else { 2 },
        );
        local.push(t);
        fold(&mut a, 1, t);
        fold(&mut wf, 1, t);
        if TOP {
            fold(&mut b, 1, t);
            fold(&mut wb, 1, t);
        }
    }
    let mut check = ZERO;
    add::<false, false>(&mut check, a[0], a[0], wf[0], ZERO);
    if TOP {
        add::<true, false>(&mut check, b[0], b[0], wb[0], ZERO);
    }
    assert_eq!(claim, check[0]);
    ps.add_scalars(&a[0][1..]);
    if TOP {
        ps.add_scalars(&b[0]);
    }
    let beta = E::from_limbs(ps.chain().unwrap().ground_t(1u64 << 61));
    let mut p = [E::ONE; 5];
    for j in 1..5 {
        p[j] = p[j - 1] * beta;
    }
    let weights = flat(&outer(&eq_table(&local), &p));
    let next = Claim {
        point: point.clone(),
        weights: linear_transpose(&weights),
        value: eval(&a[0], beta),
    };
    let top = TOP.then(|| Claim {
        value: eval(&b[0], beta) + iota(0, &point, &weights),
        point,
        weights,
    });
    (next, top)
}

pub fn prove(ps: &mut ProverState, inputs: &[State], q: &[u64]) -> [Claim; 2] {
    let l = layers(inputs, q);
    // Use this schedule directly. MAGIC_B also identifies a legacy grind-chain plan.
    let tr = ps.chain().unwrap();
    let mut r = vec![E::from_limbs(tr.ground_t(1u64 << 58))];
    r.extend(tr.draws(26).into_iter().map(E::from_limbs));
    let wb = outer(&eq_table(&r[15..24]), &eq_table(&r[24..]));
    let start = Claim {
        point: r[..15].to_vec(),
        weights: linear_transpose(&flat(&wb)),
        value: E::ZERO,
    };
    let (c, top) = layer::<true>(ps, 1, start, &l, wb);
    let (c, _) = layer::<false>(ps, 2, c, &l, vec![]);
    let (bottom, _) = layer::<false>(ps, 3, c, &l, vec![]);
    [bottom, top.unwrap()]
}
