// Full-size PCS experiment, separate from the benchmark entry.
use fs6::{Digest, Oracle, Transcript, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{
    self as b, Block, Level, domain,
    reader::{Reader, cap, dot},
};
use std::time::Instant;
mod bridge;
mod native;
mod front;
#[allow(dead_code)]
mod format;
#[allow(dead_code)]
mod keccak;
#[allow(dead_code)]
mod service;
mod signed;
mod tree;
mod wire;
const N: [usize; 3] = [1 << 23, 1 << 22, 9 << 18];
const BUDGET: [usize; 3] = [16_000_000, 5_000_000, 6_000_000];
const fn layer(
    i: usize,
    k: usize,
    height: usize,
    queries: usize,
    query_t: u64,
    blocks: &'static [Block],
) -> Level {
    assert!(N[i] <= 1 << height && N[i] > 1 << (height - 1));
    Level {
        log_k: k,
        folds: 4,
        height,
        queries,
        query_t,
        row_bytes: 256,
        blocks,
    }
}
// Reserve 1895 units of 2^-139 after the 120-bit profile's fullBad debit.
const fn threshold(price: u64) -> u64 {
    (1895u64 << 53) / price
}
const LEVELS: [Level; 3] = [
    layer(
        0,
        15,
        23,
        18,
        1241277175149,
        &[Block {
            active: &[6, 7, 8, 9],
            seed: threshold(6889),
            fold: &[
                threshold(8286),
                threshold(9846),
                threshold(13152),
                threshold(13267),
            ],
        }],
    ),
    layer(
        1,
        11,
        22,
        13,
        19231137994910,
        &[Block {
            active: &[6, 7, 8, 9],
            seed: threshold(128),
            fold: &[
                threshold(139),
                threshold(156),
                threshold(211),
                threshold(259),
            ],
        }],
    ),
    layer(
        2,
        7,
        22,
        10,
        21333302637708,
        &[Block {
            active: &[6, 7, 8, 9],
            seed: threshold(11),
            fold: &[threshold(15), threshold(17), threshold(23), threshold(30)],
        }],
    ),
];
fn transcript(o: &dyn Oracle, claim: E) -> Transcript<'_> {
    let hdr = if let Some(path) = std::env::var_os("P674_STACK") {
        // Test the actual B header and seed prefix. The test target remains
        // external until a recursive front supplies it after the seed.
        let h = std::fs::read(std::path::Path::new(&path).with_file_name("header.bin")).unwrap();
        assert_eq!(h.len(), 840);
        assert!(h.starts_with(b"Slvm6\0\0\x03"));
        h
    } else {
        let mut h = b"packed674/opening/v1".to_vec();
        codec::put_e(&mut h, claim.to_limbs());
        h
    };
    Transcript::start(o, &hdr).forbid(vec![16, 69, 261])
}
// The front may consume and extend the same transcript between bind and open.
// No aggregate weight or claim is needed to evaluate the initial codeword.
include!("opening.rs");
fn prove(o: &dyn Oracle, stack: &[u64], weights: &[E], target: E) -> Vec<u8> {
    let commitment = commit(o, stack);
    let mut tr = transcript(o, target);
    let bound = bind(&mut tr, commitment);
    let sizes = open(&mut tr, bound, weights, target);
    wire::paths_last(&tr.finish().0, sizes, 0)
}
fn verify(o: &dyn Oracle, weights: &[E], target: E, body: &[u8]) -> Option<()> {
    let mut rd = Reader {
        o,
        body,
        state: transcript(o, target).state(),
        pending: vec![],
    };
    let initial = read_commitment(&mut rd)?;
    read_opening(rd, initial, weights, target)
}
fn read_commitment(rd: &mut Reader) -> Option<(Digest, Vec<b::Sample>)> {
    Some((cap(rd)?, rd.seed(&LEVELS[0])?))
}
fn main() {
    if let Ok(path) = std::env::var("FRONT_FIXTURE") {
        return front::fixture(&path);
    }
    parallel::init();
    let _guard = verifier::subdomain::enter(true);
    if let Some(dir) = std::env::var_os("P674_PROVE") {
        return native::prove_native(std::path::Path::new(&dir));
    }
    if let Some(dir) = std::env::var_os("P674_FRONT") {
        return native::finish_front(std::path::Path::new(&dir));
    }
    if let Some(dir) = std::env::var_os("P674_SEED") {
        return native::seed(std::path::Path::new(&dir));
    }
    let args: Vec<_> = std::env::args().collect();
    let o: Box<dyn Oracle> = if let Ok(socket) = std::env::var("RF_ORACLE") {
        Box::new(service::Service::connect(&socket).unwrap())
    } else {
        let hex = std::env::var("FIXTURE_KEY").unwrap_or_else(|_| "07".repeat(32));
        assert_eq!(hex.len(), 64);
        Box::new(oracle::Local::keyed(&std::array::from_fn(|i| {
            u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap()
        })))
    };
    let (stack, weights, target) = bridge::fixture(args[1].parse().unwrap());
    if std::env::var_os("CHECK_PROJECTION").is_some() {
        signed::check_projection(&args[2], &weights, target);
        return;
    }
    if std::env::var_os("VERIFY_ONLY").is_some() {
        let body = std::fs::read(&args[2]).unwrap();
        for _ in 0..3 {
            let t = Instant::now();
            assert!(verify(o.as_ref(), &weights, target, &body).is_some());
            eprintln!("verify {:?}", t.elapsed());
        }
        return;
    }
    let start = Instant::now();
    let mut body = prove(o.as_ref(), &stack, &weights, target);
    eprintln!("opening {:?} {} bytes", start.elapsed(), body.len());
    let start = Instant::now();
    assert!(verify(o.as_ref(), &weights, target, &body).is_some());
    eprintln!("replayed {:?}", start.elapsed());
    std::fs::write(&args[2], &body).unwrap();
    if let Ok(socket) = std::env::var("OPENING_SIGN_SOCKET") {
        signed::run(&socket, o.as_ref(), &weights, target, &body, &args[2]);
    }
    if std::env::var_os("TAMPER").is_some() {
        for j in [0, 32, 144, body.len() / 2, body.len() - 1] {
            body[j] ^= 1;
            assert!(verify(o.as_ref(), &weights, target, &body).is_none());
            body[j] ^= 1;
        }
        assert!(verify(o.as_ref(), &weights, target, &body[..body.len() - 1]).is_none());
        body.push(0);
        assert!(verify(o.as_ref(), &weights, target, &body).is_none());
        eprintln!("7 corruptions rejected");
    }
}
