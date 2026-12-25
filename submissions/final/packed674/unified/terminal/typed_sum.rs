//! Single-matrix sumcheck over 20 row and 21 column variables.
//! No copy selector or second verifier appears in the transcript.
use super::{
    sponge,
    typed::{Matrix, Term, Witness},
};
use primitives::{
    field::{F64, F128 as E},
    multilinear::eq_table,
    transcript::ProverState,
};

pub trait Rows {
    fn row(&self, x: usize) -> &[Term];
}
impl Rows for Matrix {
    fn row(&self, x: usize) -> &[Term] {
        self.row(x)
    }
}

pub struct Claim {
    pub ry: Vec<E>,
    pub scale: E,
    pub private: E,
    pub plane: E,
}

fn sample(ps: &mut ProverState, bits: u32) -> E {
    // MAGIC_B also identifies a legacy grind-chain plan. Use this schedule directly.
    E::from_limbs(ps.chain().unwrap().ground_t(1u64 << (64 - bits)))
}
fn fold(v: &mut Vec<E>, r: E) {
    for i in 0..v.len() / 2 {
        v[i] = v[2 * i] + r * (v[2 * i] + v[2 * i + 1]);
    }
    v.truncate(v.len() / 2);
}

fn zero(ps: &mut ProverState, matrix: &impl Rows, z: &[u64]) -> (Vec<E>, [E; 3]) {
    let tau: Vec<_> = (0..20).map(|_| sample(ps, 1)).collect();
    let mut abc = [(); 3].map(|_| vec![E::ZERO; 1 << 20]);
    for x in 0..1 << 20 {
        for t in matrix.row(x) {
            abc[(t.o as usize).min(2)][x] += t.c.mul_base(F64(z[t.y as usize]));
        }
    }
    let mut rx = Vec::with_capacity(20);
    let mut claim = E::ZERO;
    for k in 0..20 {
        let [a, b, c] = &abc;
        let mut c0 = E::ZERO;
        let mut c1 = E::ZERO;
        let mut c2 = E::ZERO;
        for (i, w) in eq_table(&tau[k + 1..]).into_iter().enumerate() {
            let j = 2 * i;
            let da = a[j] + a[j + 1];
            let db = b[j] + b[j + 1];
            c0 += w * (a[j] * b[j] + c[j]);
            c1 += w * (da * b[j] + a[j] * db + c[j] + c[j + 1]);
            c2 += w * da * db;
        }
        assert_eq!(c0, claim + tau[k] * (c1 + c2));
        ps.add_scalars(&[c1, c2]);
        let r = sample(ps, 2);
        rx.push(r);
        claim = c0 + r * (c1 + r * c2);
        for col in &mut abc {
            fold(col, r);
        }
    }
    let end = abc.map(|v| v[0]);
    assert_eq!(claim, end[0] * end[1] + end[2]);
    ps.add_scalars(&end);
    (rx, end)
}

pub fn reduce(ps: &mut ProverState, matrix: &impl Rows, w: &Witness, low: &[u64]) -> Claim {
    assert_eq!(w.z.len(), 1 << 21);
    assert_eq!(low.len(), 1 << 21);
    let (rx, abc) = zero(ps, matrix, &w.z);
    let gamma = sample(ps, 2);
    let g = [E::ONE, gamma, gamma.square(), gamma.square()];
    let mut value = abc[0] + gamma * abc[1] + g[2] * abc[2];
    let mut a = vec![E::ZERO; 1 << 21];
    for (x, r) in eq_table(&rx).into_iter().enumerate() {
        for t in matrix.row(x) {
            a[t.y as usize] += r * g[t.o as usize] * t.c;
        }
    }
    let mut b: Vec<_> = w.z.iter().map(|&v| E::new(v, 0)).collect();
    let mut ry = Vec::with_capacity(21);
    for _ in 0..21 {
        let mut c0 = E::ZERO;
        let mut c2 = E::ZERO;
        for (u, v) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 += u[0] * v[0];
            c2 += (u[0] + u[1]) * (v[0] + v[1]);
        }
        ps.add_scalars(&[c0, c2]);
        let r = sample(ps, 2);
        value = c0 + r * (value + c2 + r * c2);
        fold(&mut a, r);
        fold(&mut b, r);
        ry.push(r);
    }
    assert_eq!(value, a[0] * b[0]);
    let plane = sponge::plane(low, &ry);
    ps.add_scalars(&[plane]);
    // The terminal check recovers z(ry) from the sumcheck endpoint.
    // If the matrix coefficient vanishes, only the separately checked
    // plane survives. Apply this same scale to typed_weights before batching.
    let scale = if a[0] == E::ZERO { E::ZERO } else { E::ONE };
    let private = b[0] + plane + sponge::typed_public(&w.public, &ry) + sponge::typed_padding(&ry);
    let private = private * scale * E::new(3, 0).inv();
    Claim {
        ry,
        scale,
        private,
        plane,
    }
}
