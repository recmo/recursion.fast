#![allow(dead_code)]
mod checkpoint;
mod format;
mod keccak;
mod rows;
mod typed;
mod witness;
use keccak::{Digest, leaf_stmt, node_stmt};
use primitives::transcript::ProverState;
use std::path::PathBuf;

fn main() {
    parallel::set_num_threads(1);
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
    fs6::oracle::install(Box::new(fs6::oracle::Local::keyed(&[7; 32])));
    let tr = fs6::Transcript::start(fs6::oracle::get(), &w.header).forbid(vec![128, 512, 1552]);
    let mut ps = ProverState::v6(tr);
    let claims = typed::reduce(&mut ps, &w.header, &w.z, &dir.join("setup"));
    assert_eq!(claims.len(), 4);
    for c in claims {
        assert!(c.check(&w.stack[..1 << 21]), "region claim {}", c.label);
    }
    let (body, tr) = ps.into_v6();
    println!("typed {} bytes {} queries", body.len(), tr.len() - 2);
    let mut wire = w.header;
    wire.extend(body);
    let dest = PathBuf::from(&args[3]);
    std::fs::create_dir_all(&dest).unwrap();
    std::fs::write(dest.join("typed.bin"), wire).unwrap();
    let mut events = Vec::new();
    for (q, a) in tr {
        events.extend_from_slice(&(q.len() as u64).to_le_bytes());
        events.extend(q);
        events.extend(a);
    }
    std::fs::write(dest.join("typed.trace"), events).unwrap();
}
