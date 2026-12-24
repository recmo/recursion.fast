#![allow(dead_code)]
mod checkpoint;
mod format;
mod keccak;
mod rows;
mod sponge;
mod tree;
mod witness;

use keccak::{Digest, leaf_stmt, node_stmt};
mod prove;
mod shared;
mod typed;
use std::io::Write;
use std::path::PathBuf;

fn main() {
    parallel::set_num_threads(4);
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
    fs6::oracle::install(Box::new(fs6::oracle::Local::keyed(&[7; 32])));
    let oracle = fs6::oracle::get();
    let (pi, trace) = prove::prove(oracle, &children, vk, &xs, &dir.join("setup"));
    let root = keccak::data_root(&xs);
    assert_eq!(&pi[168..200], &root);
    let lengths: Vec<usize> = include_str!("lengths.txt")
        .lines()
        .map(|x| x.parse().unwrap())
        .collect();
    assert_eq!(trace.len(), lengths.len());
    println!("joint bytes {} queries {}", pi.len(), trace.len());
    std::fs::write(dest.join("joint.bin"), pi).unwrap();
    let mut log = std::io::BufWriter::new(std::fs::File::create(dest.join("joint.trace")).unwrap());
    for ((q, a), len) in trace.into_iter().zip(lengths) {
        assert_eq!(q.len(), len);
        assert_eq!(oracle.ask(&q), a);
        log.write_all(&(q.len() as u64).to_le_bytes()).unwrap();
        log.write_all(&q).unwrap();
        log.write_all(&a).unwrap();
    }
    log.flush().unwrap();
}
