//! Two different Q matrices with one shared zerocheck, wiring sumcheck,
//! and degree-44 line. All claim addresses are local to the node half.
use crate::witness::address;
use primitives::{
    field::{F64, F128 as E},
    multilinear::eq_table,
    transcript::ProverState,
};
use r3core::claim::PClaim;
use r3typed::{
    circuit::{Circuit, Src, mat_weights},
    prove::interpolate,
    qbin,
};
use std::path::Path;

fn draw(ps: &mut ProverState, bits: u32) -> E {
    ps.grind(bits);
    ps.sample()
}

fn fold(v: &mut Vec<E>, r: E) {
    for i in 0..v.len() / 2 {
        v[i] = v[2 * i] + r * (v[2 * i] + v[2 * i + 1]);
    }
    v.truncate(v.len() / 2);
}

fn zerocheck(ps: &mut ProverState, q: &[Circuit; 2], z: &[Vec<F64>; 2]) -> (Vec<E>, [E; 3]) {
    let tau: Vec<_> = (0..21).map(|_| draw(ps, 1)).collect();
    let mut abc = [(); 3].map(|_| vec![E::ZERO; 1 << 21]);
    for copy in 0..2 {
        let start = copy << 20;
        for t in &q[copy].ents {
            abc[(t.o as usize).min(2)][start + t.x as usize] += t.c.mul_base(z[copy][t.y as usize]);
        }
    }
    let mut rx = Vec::new();
    let mut claim = E::ZERO;
    for k in 0..21 {
        let rest = eq_table(&tau[k + 1..]);
        let [a, b, c] = &abc;
        let (mut c0, mut c1, mut c2) = (E::ZERO, E::ZERO, E::ZERO);
        for (i, t) in rest.into_iter().enumerate() {
            let j = 2 * i;
            let da = a[j] + a[j + 1];
            let db = b[j] + b[j + 1];
            c0 += t * (a[j] * b[j] + c[j]);
            c1 += t * (da * b[j] + a[j] * db + c[j] + c[j + 1]);
            c2 += t * da * db;
        }
        assert_eq!(c0, claim + tau[k] * (c1 + c2));
        ps.add_scalars(&[c1, c2]);
        let r = draw(ps, 2);
        rx.push(r);
        claim = c0 + r * (c1 + r * c2);
        for v in &mut abc {
            fold(v, r);
        }
    }
    let end = abc.map(|v| v[0]);
    assert_eq!(claim, end[0] * end[1] + end[2]);
    ps.add_scalars(&end);
    (rx, end)
}

fn wiring(
    ps: &mut ProverState,
    q: &[Circuit; 2],
    z: &[Vec<F64>; 2],
    rx: &[E],
    abc: [E; 3],
) -> (Vec<E>, [[E; 4]; 2], E) {
    let gamma = draw(ps, 2);
    let g = mat_weights(gamma);
    let mut claim = abc[0] + gamma * abc[1] + g[2] * abc[2];
    let mut u = vec![E::ZERO; 1 << 22];
    let mut v = Vec::with_capacity(1 << 22);
    let ex = eq_table(&rx[..20]);
    let tx = rx[20];
    for copy in 0..2 {
        let factor = if copy == 0 { E::ONE + tx } else { tx };
        for t in &q[copy].ents {
            u[(copy << 21) + t.y as usize] += factor * g[t.o as usize] * ex[t.x as usize] * t.c;
        }
        v.extend(z[copy].iter().copied().map(E::from));
    }
    let mut ry = Vec::new();
    for _ in 0..22 {
        let (mut c0, mut c2) = (E::ZERO, E::ZERO);
        for (a, b) in u.chunks_exact(2).zip(v.chunks_exact(2)) {
            c0 += a[0] * b[0];
            c2 += (a[0] + a[1]) * (b[0] + b[1]);
        }
        ps.add_scalars(&[c0, c2]);
        let r = draw(ps, 2);
        claim = c0 + r * (claim + c2 + r * c2);
        fold(&mut u, r);
        fold(&mut v, r);
        ry.push(r);
    }
    assert_eq!(claim, u[0] * v[0]);
    let values = q.each_ref().map(|circ| {
        let vals = circ.phi_eval_all_o(&rx[..20], &ry[..21]);
        ps.add_scalars(&vals);
        vals
    });
    let ty = ry[21];
    let expected = (0..4).fold(E::ZERO, |a, i| {
        a + g[i] * ((E::ONE + tx) * (E::ONE + ty) * values[0][i] + tx * ty * values[1][i])
    });
    assert_eq!(u[0], expected);
    (ry, values, v[0])
}

fn regions(
    ps: &mut ProverState,
    q: &[Circuit; 2],
    z: &[Vec<F64>; 2],
    ry: &[E],
    end: E,
) -> Vec<PClaim> {
    let ey = eq_table(ry);
    let mut rv = [E::ZERO; 4];
    let mut loads: [Vec<_>; 4] = std::array::from_fn(|_| Vec::new());
    let mut public = E::ZERO;
    for copy in 0..2 {
        for reg in &q[copy].regs {
            let k = match reg.src {
                Src::Com => 0,
                Src::Sflat => 1,
                Src::Sigma => 2,
                Src::Ks => 3,
                Src::Pub | Src::Qlt | Src::One => 4,
            };
            for i in 0..reg.len() {
                let y = reg.base + i;
                let weight = ey[(copy << 21) + y];
                let value = weight.mul_base(z[copy][y]);
                if k == 4 {
                    public += value;
                    continue;
                }
                if let Some(at) = address(copy, reg.src, reg.stack_idx(i), y) {
                    rv[k] += value;
                    loads[k].push((at, weight));
                } else {
                    assert_eq!(z[copy][y], F64::ZERO);
                }
            }
        }
    }
    assert_eq!(end, rv.iter().fold(public, |a, &x| a + x));
    ps.add_scalars(&rv);
    [1, 2, 0, 3]
        .into_iter()
        .map(|i| {
            let column = std::mem::take(&mut loads[i]);
            PClaim::dense(format!("typed-{i}"), 0, 21, rv[i], move |scale, out| {
                for &(at, weight) in &column {
                    out[at] += scale * weight;
                }
            })
        })
        .collect()
}

// The point begins with the matrix selector and two output-index
// coordinates. Interpolate the line for each Q, then combine coefficients
// with the linear selector to obtain the extra degree.
fn accumulate(
    ps: &mut ProverState,
    q: &[Circuit; 2],
    hdr: &[u8],
    rx: &[E],
    ry: &[E],
    vals: [[E; 4]; 2],
) {
    let old: Vec<_> = hdr[200..920]
        .chunks_exact(16)
        .map(|b| E::from_limbs(fs6::codec::get_e(b)))
        .collect();
    let mut new: Vec<_> = (0..3).map(|_| draw(ps, 1)).collect();
    new.extend_from_slice(&rx[..20]);
    new.extend_from_slice(&ry[..21]);
    let eq = eq_table(&new[1..3]);
    let mut h = vec![E::ZERO; 45];
    // Each circuit is used for one line per process. Group consecutive
    // entries with the same row and output across eight points at a time.
    // The final single-point check can scan the entries directly, avoiding
    // reconstruction of the second circuit's uncached two-level plan.
    for copy in 0..2 {
        let yb = (0..4).fold(E::ZERO, |s, i| s + eq[i] * vals[copy][i]);
        let a = &old[1..44];
        let b = &new[1..44];
        let xs: Vec<_> = (0..44).map(|i| E::new(i, 0)).collect();
        let points: Vec<Vec<E>> = xs
            .iter()
            .take(1)
            .chain(&xs[2..])
            .map(|&t| a.iter().zip(b).map(|(&x, &y)| x + t * (x + y)).collect())
            .collect();
        let mut ys = q[copy].phi_q_many_runs(&points);
        ys.insert(1, yb);
        let coeff = interpolate(&xs, &ys);
        let start = if copy == 0 { E::ONE + old[0] } else { old[0] };
        let slope = old[0] + new[0];
        for (j, c) in coeff.into_iter().enumerate() {
            h[j] += start * c;
            h[j + 1] += slope * c;
        }
    }
    assert_eq!(h[0], old[44]);
    ps.add_scalars(&h);
    let t = draw(ps, 6);
    let point: Vec<_> = old
        .iter()
        .zip(&new)
        .map(|(&x, &y)| x + t * (x + y))
        .collect();
    let expected = (E::ONE + point[0]) * q[0].phi_q_legacy(&point[1..])
        + point[0] * q[1].phi_q_legacy(&point[1..]);
    assert_eq!(h.iter().rev().fold(E::ZERO, |a, &b| a * t + b), expected);
}

pub fn reduce(ps: &mut ProverState, hdr: &[u8], z: &[Vec<F64>; 2], setup: &Path) -> Vec<PClaim> {
    assert_eq!(hdr.len(), 952);
    assert!(z.iter().all(|v| v.len() == 1 << 21));
    let q = ["lvm6-q.bin", "lvm6-q-leaf.bin"].map(|name| {
        qbin::decode(&std::fs::read(setup.join(name)).unwrap())
            .unwrap()
            .1
            .c
    });
    let (rx, abc) = zerocheck(ps, &q, z);
    let (ry, values, end) = wiring(ps, &q, z, &rx, abc);
    let claims = regions(ps, &q, z, &ry, end);
    accumulate(ps, &q, hdr, &rx, &ry, values);
    claims
}
