// Standalone proxy for #674 dimensions using the checkout's existing CPU kernels.
use fs6::oracle::Local;
use primitives::field::F64;
use r3core::open6::balanced::{crt::Prepared, domain};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    parallel::init();
    let o = Local::keyed(&[7; 32]);
    println!("trial,level,log_k,log_n,words,random_s");
    for trial in 1..=3 {
        for (name,k,h,w,r,rw) in [
            ("packed15",15,22,32,22,32), ("packed16",16,23,16,23,16),
        ] {
            let outer = true;
            let _guard = verifier::subdomain::enter(outer);
            let msg: Vec<F64> = (0..w<<k).map(|i|F64((i as u64).wrapping_mul(12345678901234567))).collect();
            let t=Instant::now();
            let cols:Vec<_>=(0..rw).map(|i|msg[i<<k..(i+1)<<k].to_vec()).collect();
            let prep=Prepared::new(&cols);
            let mut points=vec![F64::ZERO;1<<r];
            domain::fill(&o,0,0,&mut points).unwrap();
            parallel::for_each(1<<(r-k),|j|{
                let mut out=vec![F64::ZERO;rw<<k];
                prep.block(&points[j<<k..(j+1)<<k],&mut out);
                black_box(out);
            });
            println!("{trial},{name},{k},{h},{w},{}",t.elapsed().as_secs_f64());
        }
    }
}
