#![allow(dead_code)]
mod checkpoint;
mod format;
mod keccak;
mod rows;
mod witness;
use keccak::{Digest, leaf_stmt, node_stmt};
use std::path::PathBuf;

fn main() {
    parallel::set_num_threads(1);
    parallel::init();
    let args: Vec<_> = std::env::args_os().collect();
    let dir = PathBuf::from(&args[1]);
    let read = |file: &str| std::fs::read(dir.join(file)).unwrap();
    let hex = read("vk.hex");
    let vk = std::array::from_fn(|i| {
        u8::from_str_radix(std::str::from_utf8(&hex[i * 2..i * 2 + 2]).unwrap(), 16).unwrap()
    });
    let statements = read("statements");
    let a: Digest = statements[14 * 32..15 * 32].try_into().unwrap();
    let packet = read("proof-15.bin");
    let children = checkpoint::read(&packet, &vk, &a).unwrap();
    let xs = std::fs::read(&args[2]).unwrap();
    let w = witness::build(&children, vk, &xs, &dir.join("setup"));
    assert_eq!(w.header.len(), 952);
    assert_eq!(&w.header[8..40], &a);
    assert_eq!(
        &w.header[40..72],
        &leaf_stmt(&keccak::data_root(&xs), 1 << 17)
    );
    assert_eq!(&w.header[72..104], &vk);
    assert_eq!(&w.header[104..136], &children.c);
    assert_eq!(&w.header[136..168], &children.d);
    println!(
        "header {} words {} z {} {}",
        w.header.len(),
        w.stack.len(),
        w.z[0].len(),
        w.z[1].len()
    );
}
