//! Transpose the terminal sponge and typed end claims onto the packed stack.
//! The last 1152 rows of the 29/32 sponge reduction use row 2559.
use super::stack::*;
use primitives::field::{F64, F128 as E};
use verifier::subdomain::{contract, expand};
include!("tau.rs");
pub struct Sponge<'a> {
    pub point: &'a [E],
    pub weights: &'a [E],
    pub value: E,
}
fn eq(pt: &[E], scale: E) -> Vec<E> {
    let mut out = Vec::with_capacity(1 << pt.len());
    out.push(scale);
    for &r in pt {
        for j in 0..out.len() {
            let v = out[j] * r;
            out.push(v);
            out[j] += v;
        }
    }
    out
}

fn frob(x: E, k: usize) -> E {
    (0..k).fold(x, |v, _| v.square())
}

// Transpose the bit decomposition of a physical word into the two
// GF(2^32) coordinates used by the commitment.
fn encode(bits: &[E]) -> [E; 2] {
    assert_eq!(bits.len(), 64);
    std::array::from_fn(|half| {
        let mut sum = E::ZERO;
        for (i, &tau) in TAU.iter().enumerate() {
            let mut mask = expand(1 << (32 * half + i));
            let mut v = E::ZERO;
            while mask != 0 {
                v += bits[mask.trailing_zeros() as usize];
                mask &= mask - 1;
            }
            sum += v.mul_base(F64(tau));
        }
        sum
    })
}

/// Only lanes 8 and 16 of the last trace row contain nonzero padding.
pub fn padding(sp: &Sponge) -> E {
    let rows = eq(&sp.point[..12], E::ONE);
    let seg = eq(&sp.point[12..], E::ONE);
    seg[0] * rows[2051] * (sp.weights[8 * 64] + sp.weights[16 * 64 + 63])
}

pub fn typed_padding(ry: &[E]) -> E {
    let r = eq(ry, E::ONE);
    r[WORDS + 34875] + r[WORDS + 34883].mul_base(F64(1 << 63))
}

pub fn typed_public(public: &[u64], ry: &[E]) -> E {
    assert_eq!(ry.len(), 21);
    assert!(public.len() <= 1024);
    let r = eq(ry, E::ONE);
    r[ONE_Y] + dot(&r[PUB_Y..PUB_Y + public.len()], public)
}

/// The tower claim is scaled by 1/(1+g), where g = K.ofLane 2.
pub fn typed_weights(ry: &[E]) -> Vec<E> {
    assert_eq!(ry.len(), 21);
    let at = eq(ry, E::ONE);
    let mut w = vec![E::ZERO; WORDS];
    for page in (0..17).chain(48..53) {
        let start = page * PAGE;
        let off = moved(start).unwrap();
        w[off..off + PAGE].copy_from_slice(&at[start..start + PAGE]);
    }
    w[STREAM..SIG].copy_from_slice(&at[WORDS..WORDS + 34875]);
    w[SIG..SIG + 597].copy_from_slice(&at[SIG_Y..SIG_Y + 597]);
    for l in 0..17 {
        for r in 0..449 {
            w[x_cell(r, l)] += at[XS_Y + 512 * l + 60 + r];
        }
    }
    for l in 0..4 {
        for r in 0..449 {
            w[cell(5, l, TRACE + r)] += at[YS_Y + 512 * l + 60 + r];
        }
        w[cell(5, l, 2051)] += at[MD_Y + l];
    }
    let div = E::new(3, 0).inv();
    w.into_iter()
        .flat_map(|x| {
            let low = div * x;
            [low, x + low]
        })
        .collect()
}

pub fn plane(low: &[u64], ry: &[E]) -> E {
    let lo = eq(&ry[..14], E::ONE);
    let hi = eq(&ry[14..], E::ONE);
    let mut v = E::ZERO;
    for (j, &l) in lo.iter().enumerate() {
        let mut b = contract(low[2 * BIT + j]) & ((1 << 13) - 1);
        while b != 0 {
            v += l * hi[32 + b.trailing_zeros() as usize];
            b &= b - 1;
        }
    }
    v
}

pub fn dot(w: &[E], q: &[u64]) -> E {
    assert_eq!(w.len(), q.len());
    w.iter()
        .zip(q)
        .filter(|&(_, v)| *v != 0)
        .map(|(&a, &b)| a.mul_base(F64(b)))
        .sum()
}

fn add(emit: &mut impl FnMut(usize, E), i: usize, scale: E, e: [E; 2]) {
    emit(2 * i, scale * e[0]);
    emit(2 * i + 1, scale * e[1]);
}

fn sponge(emit: &mut impl FnMut(usize, E), sp: &Sponge, bottom: bool, scale: E, inv: usize) {
    assert_eq!((sp.point.len(), sp.weights.len()), (15, 1600));
    let p: Vec<_> = sp.point.iter().map(|&x| frob(x, inv)).collect();
    let weights: Vec<_> = sp.weights.iter().map(|&x| frob(x, inv)).collect();
    let r = eq(&p[..12], scale);
    let seg = eq(&p[12..], E::ONE);
    for (l, bits) in weights.chunks_exact(64).enumerate() {
        let e = encode(bits);
        for m in usize::from(bottom)..6 {
            let col = e.map(|a| a * seg[m]);
            let seg_idx = m - usize::from(bottom);
            for (row, &v) in r[..ROWS].iter().enumerate() {
                add(emit, cell(seg_idx, l, row), v, col);
            }
            add(
                emit,
                cell(seg_idx, l, ROWS - 1),
                r[ROWS..ACTIVE].iter().copied().sum(),
                col,
            );
        }
        if !bottom {
            continue;
        }
        let col = e.map(|a| a * seg[0]);
        for row in (1..TRACE).chain(2452..2483) {
            add(emit, cell(5, l, row - 1), r[row], col);
        }
        if l >= 17 {
            continue;
        }
        for (row, &v) in r[..TRACE].iter().enumerate() {
            let i = 17 * row + l;
            if i < 34875 {
                add(emit, STREAM + i, v, col);
            }
        }
        for row in TRACE..2501 {
            add(emit, x_cell(row - TRACE, l), r[row], col);
        }
    }
}

/// Add one of the 32 conjugate linear forms to the output vector.
fn conjugate(
    emit: &mut impl FnMut(usize, E),
    sp: &[Sponge; 2],
    ry: &[E],
    mu: E,
    k: usize,
    scale: E,
) {
    let inv = (128 - k) % 128;
    sponge(emit, &sp[0], true, scale, inv);
    let mu = frob(mu, inv);
    sponge(emit, &sp[1], false, scale * mu, inv);
    let hi = eq(&ry[14..], E::ONE);
    let mut planes = E::ZERO;
    for i in 0..13 {
        planes += frob(hi[32 + i], inv).mul_base(F64(TAU[i]));
    }
    let p: Vec<_> = ry[..14].iter().map(|&x| frob(x, inv)).collect();
    for (i, v) in eq(&p, scale * mu.square() * planes).into_iter().enumerate() {
        emit(2 * BIT + i, v);
    }
}

pub fn evaluations(q: &[u64], sp: &[Sponge; 2], ry: &[E], mu: E) -> [E; 32] {
    // Accumulate directly. Repeated coordinates add by linearity, so the
    // first pass needs neither dense weights nor a separate dot product.
    let values = parallel::map_collect(32, |k| {
        let mut sum = E::ZERO;
        conjugate(
            &mut |i, v| {
                if q[i] != 0 {
                    sum += v.mul_base(F64(q[i]));
                }
            },
            sp,
            ry,
            mu,
            k,
            E::ONE,
        );
        sum
    });
    let ts: [E; 32] = values.try_into().unwrap();
    let total: E = ts.iter().enumerate().map(|(i, &t)| frob(t, i)).sum();
    assert_eq!(
        total,
        sp[0].value + padding(&sp[0]) + mu * sp[1].value + mu.square() * plane(q, ry),
        "terminal conjugate evaluations do not reconstruct the front claims"
    );
    ts
}

/// Recompute the linear forms after the transcript supplies their coefficients.
/// Each worker accumulates four forms. The final reduction writes disjoint slices.
pub fn batch(w: &mut [E], sp: &[Sponge; 2], ry: &[E], mu: E, scales: &[E; 32]) {
    let n = w.len();
    let parts = parallel::map_collect(8, |group| {
        let mut part = vec![E::ZERO; n];
        for k in 4 * group..4 * group + 4 {
            conjugate(&mut |i, v| part[i] += v, sp, ry, mu, k, scales[k]);
        }
        part
    });
    parallel::chunks_mut(w, 4096, |index, chunk| {
        for part in &parts {
            for (dst, &v) in chunk.iter_mut().zip(&part[index * 4096..]) {
                *dst += v;
            }
        }
    });
}
