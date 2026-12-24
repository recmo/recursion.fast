//! Evaluate the circuit directly on full Keccak lanes, independently of
//! the subfield transpose used to construct the packed linear forms.
use super::{claims, stack, typed::Projection};
use primitives::field::{F128 as E,F64};

fn eq(pt: &[E], i: usize) -> E {
    pt.iter().enumerate().fold(E::ONE, |a,(j,&r)| a * if i>>j&1 == 0 {E::ONE+r} else {r})
}

fn digest(inputs:&[[u64;25]], q:&[u64], point:&[E], weights:&[E], top:bool) -> E {
    let rows: Vec<_> = (0..3712).map(|r| eq(&point[..12],r)).collect();
    let mut total = E::ZERO;
    for m in 0..6 {
        let mut acc = E::ZERO;
        for l in 0..25 {
            for (r, &v) in rows.iter().enumerate() {
                let mut a = if !top && m == 0 {inputs[r][l]} else {
                    q[((m+usize::from(top)-1)*25+l)*4096+r]
                };
                let mut bits = E::ZERO;
                while a!=0 {
                    bits += weights[l*64+a.trailing_zeros() as usize];
                    a &= a-1;
                }
                acc += v*bits;
            }
        }
        total += eq(&point[12..],m)*acc;
    }
    total
}

pub fn check(inputs: &[[u64;25]], q: &[u64], views: &[Projection;2]) {
    let mut seed = 0x7d13acc6f0031581u64;
    let mut word = || { seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17; seed };
    let mut elem = || E::new(word(),word());
    let points: [[E;15];2] = std::array::from_fn(|_| std::array::from_fn(|_| elem()));
    let weights: [Vec<E>;2] = std::array::from_fn(|_| (0..1600).map(|_| elem()).collect());
    let sp = std::array::from_fn(|i| claims::Sponge {
        point:&points[i], weights:&weights[i], value:digest(inputs,q,&points[i],&weights[i],i!=0)
    });
    let ry: [E;21] = std::array::from_fn(|_| elem());
    let wire = claims::Wiring {ry:&ry,copy:[elem(),elem()]};
    let mu = elem();
    let low = stack::embed(q);
    let tw = claims::typed_weights(views,&wire);
    let mut want = E::ZERO;
    for (view,&c) in views.iter().zip(&wire.copy) {
        for &(y,_) in &view.map {
            if view.z[y].0!=0 { want += (eq(&ry,y)*c).mul_base(view.z[y]); }
        }
    }
    assert_eq!(claims::dot(&tw,&low).mul_base(F64(3)),want);
    let ts = claims::evaluations(&low,&sp,&wire,mu);
    let mut w = tw;
    let mut t = want * E::new(3,0).inv();
    let scales = std::array::from_fn(|_| elem());
    claims::batch(&mut w,&sp,&wire,mu,&scales);
    t += ts.into_iter().zip(scales).map(|(v,c)|v*c).sum::<E>();
    assert_eq!(claims::dot(&w,&low),t);
    eprintln!("checked typed projection, both sponge claims, 32 conjugates and the batched opening");
}
