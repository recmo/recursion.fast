#![allow(dead_code)]
mod checkpoint;
mod format;
mod keccak;
mod rows;
mod sponge;
mod tree;
mod witness;

use keccak::{Digest, leaf_stmt, node_stmt};
use primitives::{field::F128, transcript::ProverState};
use r3core::claim::PClaim;
use std::io::Write;
use std::path::PathBuf;

// The reduction has no other dependency on the shared opening.
mod shared {
    use super::*;
    pub struct Half {
        pub point: Vec<F128>,
        pub slices: Vec<F128>,
        pub claims: Vec<r3core::claim::PClaim>,
    }
}

fn main() {
    parallel::set_num_threads(1);
    parallel::init();
    let args: Vec<_> = std::env::args_os().collect();
    let dir = PathBuf::from(&args[1]);
    let dest = PathBuf::from(&args[3]);
    let read = |file: &str| std::fs::read(dir.join(file)).unwrap();
    let hex = read("vk.hex");
    let vk = std::array::from_fn(|i| {
        u8::from_str_radix(std::str::from_utf8(&hex[i * 2..i * 2 + 2]).unwrap(), 16).unwrap()
    });
    let statements = read("statements");
    let a: Digest = statements[14 * 32..15 * 32].try_into().unwrap();
    let children = checkpoint::read(&read("proof-15.bin"), &vk, &a).unwrap();
    let xs = std::fs::read(&args[2]).unwrap();
    let w = witness::build(&children, vk, &xs, &dir.join("setup"));
    let root = w.header[168..200].try_into().unwrap();
    assert_eq!(root, keccak::data_root(&xs));
    fs6::oracle::install(Box::new(fs6::oracle::Local::keyed(&[7; 32])));
    let tr = fs6::Transcript::start(fs6::oracle::get(), &w.header).forbid(vec![128, 512, 1552]);
    let mut ps = ProverState::v6(tr);
    let upper = &w.stack[1 << 21..];
    let is_tree = args.get(4).is_none();
    let name = if is_tree { "tree" } else { "sponge" };
    let out = if is_tree {
        tree::reduce(&mut ps, upper, &root)
    } else {
        sponge::reduce(&mut ps, &w.stack[..1 << 21])
    };
    let (body, trace) = ps.into_v6();
    println!(
        "{name} bytes {} queries {} claims {}",
        body.len(),
        trace.len() - 2,
        out.claims.len()
    );
    assert_eq!(out.claims.len(), if is_tree { 12 } else { 32 });
    assert_eq!(out.slices.len(), 64);
    let q = if is_tree { upper } else { &w.stack[..1 << 21] };
    for c in &out.claims {
        assert!(c.check(q), "bad stack claim {}", c.label);
    }
    assert!(PClaim::ring(name, 0, out.point, out.slices, 0).check(q));
    let mut fp =
        std::io::BufWriter::new(std::fs::File::create(dest.join(format!("{name}.bin"))).unwrap());
    fp.write_all(&w.header).unwrap();
    fp.write_all(&body).unwrap();
    fp.flush().unwrap();
    let mut log =
        std::io::BufWriter::new(std::fs::File::create(dest.join(format!("{name}.trace"))).unwrap());
    for (q, a) in trace {
        log.write_all(&(q.len() as u64).to_le_bytes()).unwrap();
        log.write_all(&q).unwrap();
        log.write_all(&a).unwrap();
    }
    log.flush().unwrap();
}
