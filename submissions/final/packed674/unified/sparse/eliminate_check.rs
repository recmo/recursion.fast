// Independent evaluation of the typed matrix at the transcript point.
use primitives::{field::F128 as E, multilinear::eq_table};
use std::fs::read;
fn u(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}
fn field(b: &[u8]) -> E {
    E::new(u(b), u(&b[8..]))
}
fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let trace = read(&args[1]).unwrap();
    let mut at = 0;
    let mut pt = vec![];
    for i in 0..196 {
        at += 8 + u(&trace[at..]) as usize;
        if i >= 154 {
            pt.push(field(&trace[at..]));
        }
        at += 32;
    }
    let gamma = pt[20];
    let select = [E::ONE, gamma, gamma.square(), gamma.square()];
    let x = eq_table(&pt[..20]);
    let y = eq_table(&pt[21..]);
    let entries = read(&args[2]).unwrap();
    assert_eq!(entries.len() % 24, 0);
    let mut result = E::ZERO;
    for row in entries.chunks_exact(24) {
        let k = u(row) as usize;
        result += x[(k >> 2) % x.len()] * y[k >> 22] * select[k & 3] * field(&row[8..]);
    }
    let [a, b] = result.to_limbs();
    println!("reference {a:016x} {b:016x}");
}
