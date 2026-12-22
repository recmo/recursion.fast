// Check a packed linear opening in the prover's tower fields.
use primitives::field::{F128 as E, F64};
fn frob(mut x: E, n: usize) -> E {
    for _ in 0..n { x = x.square(); }
    x
}
fn main() {
    let beta = E::from(F64(2));
    let inv = (beta + frob(beta,32)).inv();
    let mut seed = 674u64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let sub = |x: E| x + frob(x,32);
    for _ in 0..128 {
        let (mut original, mut left, mut right) = (E::ZERO,E::ZERO,E::ZERO);
        for _ in 0..256 {
            let a = sub(E::from(F64(word())));
            let b = sub(E::from(F64(word())));
            let z = a + beta*b;
            let u = E { c0: word(), c1: word() };
            let v = E { c0: word(), c1: word() };
            let t = (v + beta*u)*inv;
            original += u*a + v*b;
            left += (u + t)*z;
            right += frob(t,96)*z;
        }
        assert_eq!(original, left + frob(right,32));
    }
    println!("128 packed linear claims passed (256 pairs each)");
}
