// Standalone proxy for #674 dimensions using the checkout's existing CPU kernels.
use fs6::oracle::Local;
use primitives::field::F64;
use r3core::open6::balanced::{crt::Prepared, domain};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    parallel::init();
    let o = Local::keyed(&[7; 32]);
    println!("trial,level,log_k,rows,words,random_s");
    for trial in 1..=3 {
        for (name,k,_h,w,blocks) in [
            ("L0",15,22,32,128), ("L0",15,23,32,160), ("L1",11,22,32,1536), ("L1",11,22,32,2048), ("L2",7,21,32,16384), ("L2",7,22,32,18432),
        ] {
            let outer = true;
            let _guard = verifier::subdomain::enter(outer);
            let msg: Vec<F64> = (0..w<<k).map(|i|F64((i as u64).wrapping_mul(12345678901234567))).collect();
            let t=Instant::now();
            let cols:Vec<_>=(0..w).map(|i|msg[i<<k..(i+1)<<k].to_vec()).collect();
            let prep=Prepared::new(&cols);
            let mut points=vec![F64::ZERO;blocks<<k];
            domain::fill(&o,0,0,&mut points).unwrap();
            parallel::for_each(blocks,|j|{
                let mut out=vec![F64::ZERO;w<<k];
                prep.block(&points[j<<k..(j+1)<<k],&mut out);
                black_box(out);
            });
            println!("{trial},{name},{k},{},{w},{}",blocks<<k,t.elapsed().as_secs_f64());
        }
    }
}
