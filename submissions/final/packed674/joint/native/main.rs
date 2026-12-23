//! Offline witness generator and layout check. The typed pages start empty.
#![allow(dead_code)]
mod format;
mod keccak;
mod rows;
mod stack;
mod typed;
mod audit;
mod claims;
use std::io::Write;

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let packet = format::from_file(&std::fs::read(&args[1]).unwrap()).unwrap();
    let header = std::fs::read(&args[2]).unwrap();
    let mut q = vec![0; stack::WORDS];
    let inputs = stack::write(&mut q, &packet, header.as_slice().try_into().unwrap());
    if let Some(setup) = args.get(4) {
        parallel::init();
        let (acc, views) = typed::generate(&mut q, header.as_slice().try_into().unwrap(), setup.as_ref());
        if args.get(5).map(String::as_str)==Some("--claims") {audit::check(&inputs, &q, &views);}
        std::fs::write(format!("{}.acc", args[3]), acc[..90].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>()).unwrap();
    }
    let q32 = stack::embed(&q);
    let mut file = std::io::BufWriter::new(std::fs::File::create(&args[3]).unwrap());
    for (word, pair) in q.iter().zip(q32.chunks_exact(2)) {
        let [lo, hi] = [pair[0], pair[1]].map(verifier::subdomain::contract);
        assert!(lo < 1<<32 && hi < 1<<32);
        assert_eq!(*word, (primitives::field::F64(pair[0]) + primitives::field::F64(2) * primitives::field::F64(pair[1])).0);
        file.write_all(&word.to_le_bytes()).unwrap();
    }
    file.flush().unwrap();
}
