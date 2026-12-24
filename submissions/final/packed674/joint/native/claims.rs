//! Linear forms consumed by the packed opening after the joint terminal.
use primitives::field::{F128 as E, F64};
use verifier::subdomain::expand;
use crate::{stack, typed::Projection};
include!("tau.rs");

pub struct Sponge<'a> {
    pub point: &'a [E],
    pub weights: &'a [E],
    pub value: E,
}

pub struct Wiring<'a> {
    pub ry: &'a [E],
    pub copy: [E; 2],
}

fn eq(pt: &[E], scale: E) -> Vec<E> {
    let mut out = Vec::with_capacity(1<<pt.len());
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
    (0..k).fold(x, |v,_| v.square())
}

// Transpose the bit decomposition of a physical word into the two
// GF(2^32) coordinates used by the commitment.
fn encode(bits: &[E]) -> [E; 2] {
    assert_eq!(bits.len(),64);
    std::array::from_fn(|half| {
        let mut sum = E::ZERO;
        for (i,&tau) in TAU.iter().enumerate() {
            let mut mask = expand(1 << (32*half+i));
            let mut v = E::ZERO;
            while mask != 0 {
                v += bits[mask.trailing_zeros() as usize];
                mask &= mask-1;
            }
            sum += v.mul_base(F64(tau));
        }
        sum
    })
}

pub fn typed_weights(views: &[Projection; 2], wiring: &Wiring) -> Vec<E> {
    assert_eq!(wiring.ry.len(),21);
    let at = eq(wiring.ry, E::ONE);
    let mut w = vec![E::ZERO; stack::WORDS];
    for (view, &c) in views.iter().zip(&wiring.copy) {
        for &(y,i) in &view.map {
            w[i] += at[y]*c;
        }
    }
    let one_over = E::new(3,0).inv();
    w.into_iter().flat_map(|x| {
        let low = one_over*x;
        [low, x+low]
    }).collect()
}

pub fn plane(q: &[u64], wire: &Wiring) -> E {
    let lo = eq(&wire.ry[..14],E::ONE);
    let hi = eq(&wire.ry[14..],E::ONE);
    let mut v = E::ZERO;
    for (j,&l) in lo.iter().enumerate() {
        let mut bits = (verifier::subdomain::contract(q[(127<<14)+j]) as u32) & ((1<<23)-1);
        while bits != 0 {
            let i = bits.trailing_zeros() as usize;
            v += l * hi[16+i-11*usize::from(i>=11)] * wire.copy[usize::from(i>=11)];
            bits &= bits-1;
        }
    }
    v
}

pub fn dot(w: &[E], q: &[u64]) -> E {
    assert_eq!(w.len(),q.len());
    w.iter().zip(q).filter(|&(_,v)| *v!=0).map(|(&a,&b)| a.mul_base(F64(b))).sum()
}

fn add(w: &mut [E], i: usize, scale: E, e: [E;2]) {
    w[2*i] += scale*e[0];
    w[2*i+1] += scale*e[1];
}

fn sponge(w: &mut [E], sp: &Sponge, bottom: bool, scale: E, inv: usize) {
    assert_eq!((sp.point.len(),sp.weights.len()),(15,1600));
    let p: Vec<_> = sp.point.iter().map(|&x| frob(x,inv)).collect();
    let weights: Vec<_> = sp.weights.iter().map(|&x| frob(x,inv)).collect();
    let r = eq(&p[..12],scale);
    let seg = eq(&p[12..],E::ONE);
    for (l,bits) in weights.chunks_exact(64).enumerate() {
        let e = encode(bits);
        for m in usize::from(bottom)..6 {
            let off = (25*(m-usize::from(bottom))+l)*4096;
            let col = e.map(|a| a*seg[m]);
            for (row,&v) in r[..3712].iter().enumerate() {
                add(w,off+row,v,col);
            }
        }
        if !bottom {continue}
        let col = e.map(|a| a*seg[0]);
        for row in (1..2752).chain(3152..3183) {
            add(w,(125+l)*4096+row-1,r[row],col);
        }
        if l >= 17 {continue}
        let mut lower = [E::ZERO;64];
        lower[8..].copy_from_slice(&bits[..56]);
        let mut carry = [E::ZERO;64];
        carry[..8].copy_from_slice(&bits[56..]);
        let a = encode(&lower).map(|x| x*seg[0]);
        let b = encode(&carry).map(|x| x*seg[0]);
        for (row,&v) in r[..2752].iter().enumerate() {
            let i = 17*row+l;
            match i {
                0..19758 => add(w,(29<<15)+i,v,col),
                19758..46782 => {
                    let j = (30<<15)+i-19758;
                    add(w,j,v,a);
                    add(w,j+1,v,b);
                }
                _ => add(w,(29<<15)+i-27013,v,col),
            }
        }
        for row in 2752..3202 {
            add(w,stack::x_cell(row,l),r[row],col);
        }
    }
}

/// Add one of the 32 conjugate linear forms to the output vector.
pub fn conjugate(w: &mut [E], sp: &[Sponge;2], wire: &Wiring, mu: E, k: usize, scale: E) {
    let inv = (128-k)%128;
    sponge(w,&sp[0],true,scale,inv);
    let mu = frob(mu,inv);
    sponge(w,&sp[1],false,scale*mu,inv);
    let hi = eq(&wire.ry[14..],E::ONE);
    let mut planes = E::ZERO;
    for i in 0..23 {
        let copy = usize::from(i>=11);
        let c = hi[16+i-11*copy]*wire.copy[copy];
        planes += frob(c,inv).mul_base(F64(TAU[i]));
    }
    let p: Vec<_> = wire.ry[..14].iter().map(|&x| frob(x,inv)).collect();
    for (cell,v) in w[127<<14..].iter_mut().zip(eq(&p,scale*mu.square()*planes)) {
        *cell += v;
    }
}

pub fn evaluations(q: &[u64], sp: &[Sponge;2], wire: &Wiring, mu: E) -> [E;32] {
    // Bound temporary storage to eight 32 MiB vectors even on wider hosts.
    let groups = parallel::map_collect(8, |group| {
        let mut w = vec![E::ZERO; 1<<21];
        std::array::from_fn::<_,4,_>(|offset| {
            w.fill(E::ZERO);
            conjugate(&mut w,sp,wire,mu,4*group+offset,E::ONE);
            dot(&w,q)
        })
    });
    let ts: [E;32] = std::array::from_fn(|k| groups[k/4][k%4]);
    let total: E = ts.iter().enumerate().map(|(i,&t)| frob(t,i)).sum();
    assert_eq!(total,sp[0].value+mu*sp[1].value+mu.square()*plane(q,wire),
        "joint conjugate evaluations do not reconstruct the front claims");
    ts
}

/// Recompute the linear forms after the transcript supplies their coefficients.
/// Each worker accumulates four forms. The final reduction writes disjoint slices.
pub fn batch(w: &mut [E], sp: &[Sponge;2], wire: &Wiring, mu: E, scales: &[E;32]) {
    let n = w.len();
    let parts = parallel::map_collect(8, |group| {
        let mut part = vec![E::ZERO; n];
        for k in 4*group..4*group+4 {
            conjugate(&mut part,sp,wire,mu,k,scales[k]);
        }
        part
    });
    parallel::chunks_mut(w,4096,|index,chunk| {
        for part in &parts {
            for (dst,&v) in chunk.iter_mut().zip(&part[index*4096..]) {
                *dst += v;
            }
        }
    });
}
