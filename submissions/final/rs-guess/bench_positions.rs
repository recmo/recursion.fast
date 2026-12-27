//! Test each round against 7059e2f, then alternate measurement order.
#![allow(unused_imports, dead_code)]
#[cfg(not(all(target_feature="avx2", target_feature="vpclmulqdq")))]
compile_error!("requires hardware F128x8");
mod old;
mod new;
use primitives::field::F128;
use std::{hint::black_box, time::Instant};

fn vector(n: usize, mut seed: u64) -> Vec<F128> {
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    (0..n).map(|_| F128::new(next(), next())).collect()
}

fn main() {
    let weights = vector(512, 67);
    let point = vector(9, 21);
    for halves in [2, 4, 6, 8] {
        let a = vector(512*halves, 51);
        let b = vector(512*halves, 37);
        let mut x = old::PositionTables { a: a.clone(), b: b.clone() };
        let mut y = new::PositionTables { a, b };
        x.mask_a(&weights);
        y.mask_a(&weights);
        assert_eq!(x.a, y.a);
        for (i,&r) in point.iter().enumerate() {
            let suffix = &weights[..256 >> i];
            assert_eq!(x.round(suffix), y.round(suffix));
            x.bind(r);
            y.bind(r);
            assert_eq!((&x.a,&x.b),(&y.a,&y.b));
        }
    }

    let a = vector(3072, 151);
    let b = vector(3072, 137);
    const REPEATS: usize = 512;
    macro_rules! time {
        ($module:ident) => {{
            let start = Instant::now();
            for _ in 0..REPEATS {
                let mut t = $module::PositionTables { a: a.clone(), b: b.clone() };
                t.mask_a(black_box(&weights));
                for (i,&r) in point.iter().enumerate() {
                    black_box(t.round(&weights[..256 >> i]));
                    t.bind(r);
                }
                black_box(t);
            }
            start.elapsed().as_nanos() / REPEATS as u128
        }};
    }
    let _ = (time!(old), time!(new));
    println!("pair,old_ns,new_ns");
    for i in 0..16 {
        let (old,new);
        if i%2 == 0 {
            old = time!(old);
            new = time!(new);
        } else {
            new = time!(new);
            old = time!(old);
        }
        println!("{i},{old},{new}");
    }
}
