//! Evaluate both endpoint digests directly on uncompressed Keccak states,
//! independent of the conjugate transpose and the public padding correction.
use crate::{sponge::*, stack::*};
use primitives::field::{F64, F128 as E};
use primitives::multilinear::eq_table;
fn endpoint(inputs: &[[u64; 25]], q: &[u64], pt: &[E], weights: &[E], top: bool) -> E {
    let rows = eq_table(&pt[..12]);
    let seg = eq_table(&pt[12..]);
    let mut total = E::ZERO;
    for m in 0..6 {
        for r in 0..ACTIVE {
            let words = if !top && m == 0 {
                inputs[r]
            } else {
                state(q, m + usize::from(top) - 1, r)
            };
            let mut value = E::ZERO;
            for (l, mut word) in words.into_iter().enumerate() {
                while word != 0 {
                    value += weights[64 * l + word.trailing_zeros() as usize];
                    word &= word - 1;
                }
            }
            total += seg[m] * rows[r] * value;
        }
    }
    total
}

pub fn check(inputs: &[[u64; 25]], q: &[u64], public: &[u64]) {
    parallel::set_num_threads(2);
    parallel::init();
    let mut seed = 0x5fe3e588e3f07141u64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut elem = || E::new(word(), word());
    let points: [[E; 15]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| elem()));
    let weights: [Vec<_>; 2] = std::array::from_fn(|_| (0..1600).map(|_| elem()).collect());
    let sp = std::array::from_fn(|i| Sponge {
        point: &points[i],
        weights: &weights[i],
        value: endpoint(inputs, q, &points[i], &weights[i], i != 0),
    });
    let ry: [E; 21] = std::array::from_fn(|_| elem());
    let mu = elem();
    let low = embed(q);
    let at = eq_table(&ry);
    let range = |start: usize, end: usize| {
        (start..end)
            .map(|i| at[i].mul_base(F64(view(q, public, i))))
            .sum::<E>()
    };
    assert_eq!(typed_public(public, &ry), range(PUB_Y, XS_Y) + at[ONE_Y]);
    assert_eq!(typed_padding(&ry), range(WORDS + 34875, SIG_Y));
    assert_eq!(plane(&low, &ry), range(32 * PAGE, 45 * PAGE));
    let full = range(0, ONE_Y + 1);
    let mut w = typed_weights(&ry);
    let mut t = dot(&w, &low);
    assert_eq!(
        t.mul_base(F64(3)) + typed_public(public, &ry) + typed_padding(&ry) + plane(&low, &ry),
        full
    );
    drop(at);
    let ts = evaluations(&low, &sp, &ry, mu);
    let scales = std::array::from_fn(|_| elem());
    batch(&mut w, &sp, &ry, mu, &scales);
    t += ts.into_iter().zip(scales).map(|(v, c)| v * c).sum::<E>();
    assert_eq!(dot(&w, &low), t);
    println!(
        "checked terminal virtual stack, both direct sponge claims, affine padding, plane, public, all 32 conjugates and opening batch"
    );
}
