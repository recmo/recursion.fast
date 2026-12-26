#![allow(dead_code)]
mod format;
mod keccak;
mod rows;
mod terminal;
use std::fs::{read, write};
fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    if args[1] == "--front" {
        terminal::front_fixture(args[2].to_str().unwrap());
        return;
    }
    let threads = std::env::var("TERMINAL_THREADS")
        .map_or(4, |n| n.parse().expect("invalid thread count"));
    parallel::set_num_threads(threads);
    parallel::init();
    let matrix = read(&args[1]).unwrap();
    let packet = format::from_file(&read(&args[2]).unwrap()).unwrap();
    let vk = packet.pi[72..104].try_into().unwrap();
    let f = keccak::node_stmt(
        packet.pi[8..40].try_into().unwrap(),
        packet.pi[40..72].try_into().unwrap(),
    );
    fs6::oracle::install(Box::new(fs6::oracle::Local::keyed(&[7; 32])));
    let oracle = fs6::oracle::get();
    let (pi, tr) = terminal::prove(oracle, &packet, vk, f, &matrix);
    println!("terminal {} bytes {} queries", pi.len(), tr.len());
    let mut log = Vec::new();
    for (q, a) in tr {
        assert_eq!(oracle.ask(&q), a);
        log.extend_from_slice(&(q.len() as u64).to_le_bytes());
        log.extend(q);
        log.extend(a);
    }
    let out = std::path::Path::new(&args[3]);
    write(out.join("statement.bin"), f).unwrap();
    write(out.join("vk.bin"), vk).unwrap();
    write(out.join("terminal.bin"), pi).unwrap();
    write(out.join("terminal.trace"), log).unwrap();
}
