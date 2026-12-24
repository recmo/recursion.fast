//! Development step driver. Its output is J for A and B, never a proof of F.
#![allow(dead_code)]
mod checkpoint;
mod format;
mod keccak;
mod prove;
mod rows;
mod service;
mod shared;
mod sponge;
mod tree;
mod typed;
mod witness;

use fs6::oracle;
use keccak::{Digest, leaf_stmt, node_stmt};
use std::io::Write;
use std::path::PathBuf;

fn hex(s: &str) -> Digest {
    let v = s.trim();
    assert_eq!(v.len(), 64);
    std::array::from_fn(|i| u8::from_str_radix(&v[2 * i..2 * i + 2], 16).unwrap())
}

fn main() {
    assert_eq!(std::env::args().nth(1).as_deref(), Some("step"));
    let setup = PathBuf::from(std::env::var_os("RF_SETUP").unwrap());
    let vk = hex(&std::fs::read_to_string("vk.hex").unwrap());
    parallel::set_num_threads(4);
    parallel::init();
    println!("ready");
    std::io::stdout().flush().unwrap();
    let mut go = String::new();
    std::io::stdin().read_line(&mut go).unwrap();
    assert_eq!(go.trim(), "go");

    let a = hex(&std::fs::read_to_string("prev.stmt").unwrap());
    let children = checkpoint::read(&std::fs::read("prev.bin").unwrap(), &vk, &a)
        .expect("step requires a signed checkpoint under the current key");
    let xs = std::fs::read("leaf.bin").unwrap();
    assert_eq!(xs.len(), 1 << 22);
    let path = std::env::var("RF_ORACLE").unwrap();
    let signer = service::Service::connect(&path).unwrap();
    match std::fs::read_to_string("oracle.key") {
        Ok(s) => oracle::install(Box::new(oracle::Local::keyed(&hex(&s)))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound =>
            oracle::install(Box::new(service::Service::connect(&path).unwrap())),
        Err(e) => panic!("read oracle.key: {e}"),
    }
    let j = prove::prove_signed(oracle::get(), &children, vk, &xs, &setup, |qs| signer.sign(qs));
    assert_eq!(signer.signs.load(std::sync::atomic::Ordering::Relaxed), 1);
    let b = leaf_stmt(&keccak::data_root(&xs), 1 << 17);
    assert_eq!(&j.pi[8..40], &a);
    assert_eq!(&j.pi[40..72], &b);
    assert_eq!(&j.pi[72..104], &vk);
    let _messages = rows::messages(&j, vk, node_stmt(&a, &b));
    let bytes = format::to_file(&j);
    assert_eq!(bytes.len(), 450199);
    std::fs::write("proof.bin", bytes).unwrap();
    println!("done");
    std::io::stdout().flush().unwrap();
}
