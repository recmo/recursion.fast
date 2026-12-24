//! Offline bridge for a signed Pure4 file from integrated/replay.py.
#[allow(dead_code)]
mod format;
#[allow(dead_code)]
mod keccak;
mod opening;
mod witness;

fn main() -> std::io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let input = args.next().expect("expected signed Pure4 file");
    let output = args.next().expect("expected private input path");
    let stmt = args.next().expect("expected 32-byte statement");
    let opening = args.next().expect("expected opening path");
    assert!(args.next().is_none());
    let p = format::from_file(&std::fs::read(input)?).expect("invalid signed file");
    let words = witness::encode(&p.pi, p.tr.iter().map(|(_, a)| a)).expect("expected Pure4 mode 2");
    parallel::init();
    let _guard = verifier::subdomain::enter(true);
    let vk = p.pi[88..120].try_into().unwrap();
    let mut c: [u8; 32] = std::fs::read(stmt)?.try_into().unwrap();
    // Public fixture oracle for the isolated opening test.
    let o = fs6::oracle::Local::keyed(&[7; 32]);
    let (value, mut proof) = opening::prove(&o, &vk, &c, &words);
    assert_eq!(opening::verify(&o, &vk, &c, &proof), Some(value));
    std::fs::write(opening, &proof)?;
    println!("input evaluation opening: {} bytes", proof.len());
    c[0] ^= 1;
    assert!(opening::verify(&o, &vk, &c, &proof).is_none());
    c[0] ^= 1;
    for i in [0, 32, proof.len() / 2, proof.len() - 1] {
        proof[i] ^= 1;
        assert!(opening::verify(&o, &vk, &c, &proof).is_none());
        proof[i] ^= 1;
    }
    for len in [0, 31, 48, proof.len() - 1] {
        assert!(opening::verify(&o, &vk, &c, &proof[..len]).is_none());
    }
    proof.push(0);
    assert!(opening::verify(&o, &vk, &c, &proof).is_none());
    let bytes: Vec<_> = words.into_iter().flat_map(u64::to_le_bytes).collect();
    std::fs::write(output, bytes)
}
