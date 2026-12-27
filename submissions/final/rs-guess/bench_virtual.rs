// Alternate the previous and parallel lane builders on exactly the same stack.
#[cfg(not(target_feature = "avx2"))]
compile_error!("AVX2 or better required");
use primitives::field::F64;
use r3core::layout::{b, SP17, SpLay, HALF_LOG, MSG_LANES, SPLIT};
use std::{hint::black_box, time::Instant};

const LANES: usize = 25;
mod old { use super::*; include!("old.rs"); }
mod new { use super::*; include!("new.rs"); }

fn main() {
    parallel::set_num_threads(8);
    parallel::init();
    let mut seed = 41u64;
    let stack: Vec<_> = (0..1<<22).map(|_| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        F64(seed)
    }).collect();
    for lay in [&SP17, &b::SP] {
        assert_eq!(old::virtual_y(lay, &stack), new::virtual_y(lay, &stack));
    }
    let measure = |f: fn(&SpLay, &[F64]) -> Vec<F64>| {
        let start = Instant::now();
        for _ in 0..64 {
            black_box(f(black_box(&b::SP), black_box(&stack)));
        }
        start.elapsed().as_nanos()/64
    };
    println!("pair,old_ns,new_ns");
    for i in 0..24 {
        let (a,b) = if i%2 == 0 {
            (measure(old::virtual_y), measure(new::virtual_y))
        } else {
            let b = measure(new::virtual_y);
            (measure(old::virtual_y),b)
        };
        println!("{i},{a},{b}");
    }
}
