//! Three eight-round Keccak segments and a single two-child sponge link.
//! Uses the zero-padded fourth segment specified by SpD8.
use crate::shared::Half;
use keccak_gkr::{OutputClaim, Shape, Witness};
use primitives::{
    field::{F64, F128 as E},
    multilinear::eq_table,
    transcript::ProverState,
};
use r3core::claim::PClaim;

const N: usize = 4096;
const Y: usize = 96 * N;
const X: usize = 1536 * 1024;
const M: usize = 10 * 32768;

fn groups(ps: &mut ProverState, n: usize) -> Vec<E> {
    (0..n)
        .map(|_| {
            ps.grind(1);
            ps.sample()
        })
        .collect()
}

fn col(q: &[F64], eq: &[E], base: usize) -> E {
    eq.iter()
        .enumerate()
        .map(|(i, &r)| r * E::new(q[base + i].0, 0))
        .sum()
}

fn lanes(q: &[F64], at: usize, n: usize, eq: &[E], k: usize) -> E {
    (0..n).map(|l| eq[l] * E::new(q[at + l * N + k].0, 0)).sum()
}

fn continues(k: usize) -> bool {
    (1..1163).contains(&k)
        || (1996..2027).contains(&k)
        || (2049..3638).contains(&k)
        || (4044..4075).contains(&k)
}

/// Degree-two sumcheck of shift*Y + eq*(input + message).
fn shift(ps: &mut ProverState, mut t: [Vec<E>; 4]) -> (Vec<E>, [E; 4]) {
    let mut claim = E::ZERO;
    let mut point = Vec::new();
    for _ in 0..12 {
        let half = t[0].len() / 2;
        let (mut c0, mut c2) = (E::ZERO, E::ZERO);
        for i in 0..half {
            for j in [0, 2] {
                let (a, b) = (&t[j], &t[j + 1]);
                c0 += a[2 * i] * b[2 * i];
                c2 += (a[2 * i] + a[2 * i + 1]) * (b[2 * i] + b[2 * i + 1]);
            }
        }
        ps.add_round_poly(&[c0, claim + c2, c2], false);
        let x = ps.sample();
        point.push(x);
        claim = c0 + x * (claim + c2 + x * c2);
        for v in &mut t {
            for i in 0..half {
                v[i] = v[2 * i] + x * (v[2 * i] + v[2 * i + 1]);
            }
            v.truncate(half);
        }
    }
    let end = t.map(|v| v[0]);
    assert_eq!(claim, end[0] * end[1] + end[2] * end[3]);
    (point, end)
}

fn link(ps: &mut ProverState, q: &[F64], claims: &mut Vec<PClaim>) {
    let draws = groups(ps, 17);
    let eq = eq_table(&draws[..12]);
    let om = eq_table(&draws[12..]);
    let mut sc = vec![E::ZERO; N];
    let mut y = vec![E::ZERO; N];
    let mut rest = vec![E::ZERO; N];
    for k in 0..N {
        let r = k % 2048;
        let copy = k / 2048;
        if continues(k + 1) {
            sc[k] = eq[k + 1];
        }
        y[k] = lanes(q, Y, 25, &om, k);
        rest[k] = lanes(q, 0, 25, &om, k);
        for l in 0..17 {
            let at = if r < 1590 {
                M + copy * 32768 + 17 * r + l
            } else if r >= 1596 {
                X + l * 1024 + copy * 512 + r - 1536
            } else {
                continue;
            };
            rest[k] += om[l] * E::new(q[at].0, 0);
        }
        assert_eq!(rest[k], if continues(k) { y[k - 1] } else { E::ZERO });
    }
    let (p, end) = shift(ps, [sc, y, eq, rest]);
    let eqp = eq_table(&p);
    let weighted = |base: usize, pt: &[E], n: usize| {
        let powers = eq_table(pt);
        let terms: Vec<_> = (0..n)
            .map(|l| (base + l * powers.len(), pt.to_vec(), om[l]))
            .collect();
        let value: E = terms
            .iter()
            .map(|(at, _, a)| *a * col(q, &powers, *at))
            .sum();
        (value, PClaim::points("sponge lanes", 0, 21, value, terms))
    };
    let (yy, cy) = weighted(Y, &p, 25);
    let (ii, ci) = weighted(0, &p, 25);
    let mut mw = vec![E::ZERO; 65536];
    for copy in 0..2 {
        for r in 0..1590 {
            for l in 0..17 {
                mw[copy * 32768 + 17 * r + l] = eqp[copy * 2048 + r] * om[l];
            }
        }
    }
    let mm = col(q, &mw, M);
    let cm = PClaim::dense("sponge streams", 5, 16, mm, move |scale, w| {
        for (x, &c) in w.iter_mut().zip(&mw) {
            *x += scale * c;
        }
    });
    let xpoint = |n: usize, k: usize| {
        let mut pt = p[..n].to_vec();
        pt.extend((0..9 - n).map(|i| E::new(((k >> i) & 1) as u64, 0)));
        pt.push(p[11]);
        weighted(X, &pt, 17)
    };
    let (xx, cx) = xpoint(9, 0);
    let (lo, cl) = xpoint(6, 0);
    let (end60, ch) = xpoint(2, 15);
    let xnet = xx + eq_table(&p[6..9])[0] * lo + eq_table(&p[2..9])[15] * end60;
    assert_eq!(end[1], yy);
    assert_eq!(end[3], ii + mm + p[9] * p[10] * xnet);
    ps.add_scalars(&[yy, ii, mm, xx, lo, end60]);
    claims.extend([cy, ci, cm, cx, cl, ch]);
}

pub fn reduce(ps: &mut ProverState, q: &[F64]) -> Half {
    assert_eq!(q.len(), 1 << 21);
    let instance = groups(ps, 12);
    let eq = eq_table(&instance);
    let lanes = std::array::from_fn(|l| col(q, &eq, Y + l * N));
    ps.add_scalars(&lanes);
    let shape = Shape::new(N, 8);
    let committed = &q[..1 << 19];
    let witness = Witness::from_committed(shape, N, committed);
    let (out, _) = witness.prove_unpacked_with(
        ps,
        committed,
        &OutputClaim {
            instance: instance.clone(),
            lanes,
        },
        keccak_gkr::unpacked::UnpackedMode::P17_STEP,
    );
    let middle = out.outputs.unwrap();
    assert_eq!(middle.point.len(), 19);
    let mut claims = vec![PClaim::point(
        "sponge middle",
        0,
        middle.point,
        middle.value,
    )];
    for (l, v) in lanes.into_iter().enumerate() {
        claims.push(PClaim::point("sponge output", 96 + l, instance.clone(), v));
    }
    link(ps, q, &mut claims);
    assert_eq!(claims.len(), 32);
    let mut point = out.inputs.point;
    assert_eq!(point.len(), 19);
    point.extend([E::ZERO; 2]);
    Half {
        point,
        slices: out.inputs.slices,
        claims,
    }
}
