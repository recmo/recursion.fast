// Standalone proxy for #674 dimensions using the checkout's existing CPU kernels.
use fs6::oracle::{Local, batch};
use primitives::field::F64;
use r3core::open6::balanced::{crt::Prepared, domain};
use std::hint::black_box;
use std::time::Instant;

fn main() {
    parallel::init();
    let o = Local::keyed(&[7; 32]);
    println!("trial,level,log_k,log_n,words,additive_s,hash_leaves_s,hash_parents_s,random_log_n,random_words,random_s");
    for trial in 1..=3 {
        for (name,k,h,w,r,rw) in [
            ("leaf0",14,22,96,21,96), ("pure0",14,22,98,21,98),
            ("inner1",9,20,64,20,64), ("final0",15,25,32,22,64),
            ("final1",11,24,32,21,32), ("final2",7,24,32,20,32)
        ] {
            let outer = name.starts_with("final");
            let mixed = std::env::var_os("MIXED").is_some();
            if mixed && !matches!(name, "final1" | "final2") { continue; }
            let r = r + usize::from(mixed);
            let _guard = verifier::subdomain::enter(outer);
            let msg: Vec<F64> = (0..w<<k).map(|i|F64((i as u64).wrapping_mul(12345678901234567))).collect();
            let _ = pcs::ntt::AdditiveNttF64::standard(h);
            let t = Instant::now();
            let _cw = pcs::open6::Deferred::encode(&msg,w,h-k,&|_,rows|{black_box(rows);});
            let enc=t.elapsed().as_secs_f64();
            let mut digests=vec![[0u8;32];1<<18];
            let mut hash = |len:usize,n:usize| {
                let t=Instant::now();
                for i in (0..n).step_by(digests.len()) {
                    let end=(n-i).min(digests.len());
                    batch(&o,&mut digests[..end],&|j,b| {
                        b.resize(len,7);
                        b[..8].copy_from_slice(&(i+j).to_le_bytes());
                    });
                    black_box(&digests);
                }
                t.elapsed().as_secs_f64()
            };
            let leaf=hash(8*w+if outer {5} else {0},1<<h);
            let nodes=if outer {hash(69,(1<<h)-1)} else {hash(128,((1<<h)-64)/3)};
            let t=Instant::now();
            let cols:Vec<_>=(0..rw).map(|i|msg[(i%w)<<k..((i%w)+1)<<k].to_vec()).collect();
            let prep=Prepared::new(&cols);
            let mut points=vec![F64::ZERO;1<<r];
            domain::fill(&o,0,0,&mut points).unwrap();
            parallel::for_each(1<<(r-k),|j|{
                let mut out=vec![F64::ZERO;rw<<k];
                prep.block(&points[j<<k..(j+1)<<k],&mut out);
                black_box(out);
            });
            println!("{trial},{name},{k},{h},{w},{enc},{leaf},{nodes},{r},{rw},{}",t.elapsed().as_secs_f64());
        }
    }
}
