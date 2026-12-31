//! Copy alongside the staged 14/11/9 terminal modules before compiling.
#![allow(dead_code)]
mod front;
mod packing;
mod compact_wire;
mod wire;
const ROW: usize = 256;
const SUFFIX: usize = 64;
struct Level { queries: usize }
const LEVELS: [Level;3] = [Level{queries:14},Level{queries:11},Level{queries:9}];
mod tree {
    pub const fn opening_bytes(i: usize) -> usize {
        super::ROW - if i == 2 {16} else {0}
    }
}
fn main() {
    let args: Vec<_> = std::env::args().collect();
    let packet = std::fs::read(&args[1]).unwrap();
    let len = usize::from_le_bytes(packet[..8].try_into().unwrap());
    let mut pi = packing::unpack(&packet[8..8+len-59]).unwrap();
    pi.splice(8..8, [0;96]);
    let pos = wire::L2 + 824 + 64*16;
    let tag: Vec<_> = pi.splice(pos..pos+32, [0;144]).collect();
    let data = compact_wire::decode(&pi).unwrap();
    let expanded = front::expand(&data).unwrap();
    std::fs::write(&args[2], [&tag[..],&expanded[120..],&data[wire::FRONT..]].concat()).unwrap();
}
