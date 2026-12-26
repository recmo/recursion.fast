//! Standalone full-domain opening with an externally supplied stack claim.
#![allow(dead_code)]
use fs6::{Digest, Oracle, Transcript, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{
    self as b,
    reader::{Reader, cap, dot},
};
use std::time::Instant;

mod compact_wire;
mod domain;
mod layout;
mod profile;
mod signed;
mod tree;
mod wire;
use profile::{LEVELS, N, QUERY_BITS, ROW, SUFFIX, threshold};

const LOW: [usize; 3] = [24832, 1552, 97];

// An isolated opening has no recursive front or public header.
mod front {
    pub const LOGICAL: usize = 840;
    pub const PACKED: usize = 0;
    pub fn pack(fields: &[u8]) -> Option<Vec<u8>> {
        fields.is_empty().then(Vec::new)
    }
}

mod bridge;
mod placement;
include!("opening.rs");

fn transcript(o: &dyn Oracle, claim: E) -> Transcript<'_> {
    let mut hdr = b"packed674/opening/14".to_vec();
    codec::put_e(&mut hdr, claim.to_limbs());
    Transcript::start(o, &hdr).forbid(vec![16, 69, tree::leaf_bytes(0) + 5, ROW + 5])
}

fn verify(o: &dyn Oracle, weights: &[E], target: E, proof: &[u8]) -> Option<()> {
    let body = compact_wire::decode(proof)?;
    let mut rd = Reader {
        o,
        body: &body,
        state: transcript(o, target).state(),
        pending: vec![],
    };
    let initial = (cap(&mut rd)?, rd.seed(&LEVELS[0])?);
    read_opening(rd, initial, weights, target)
}

fn main() {
    parallel::set_num_threads(8);
    parallel::init();
    let _guard = verifier::subdomain::enter(true);
    let o = oracle::Local::keyed(&[7; 32]);
    let live = bridge::supported();
    let mut seed = 739391u64;
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut q = vec![0u64; 1 << 21];
    let mut w = vec![E::ZERO; 1 << 21];
    let mut target = E::ZERO;
    for (i, &used) in live.iter().enumerate() {
        if used {
            for j in 4 * i..4 * i + 4 {
                q[j] = verifier::subdomain::expand(word() & 0xffff_ffff);
                w[j] = E::new(word(), word());
                target += w[j] * E::from(F64(q[j]));
            }
        }
    }
    let start = Instant::now();
    let mut tr = transcript(&o, target);
    let bound = bind(&mut tr, commit(&o, &q));
    let sizes = open(&mut tr, bound, &w, target);
    let body = wire::assemble(&[], &tr.finish().0, sizes);
    let mut proof = compact_wire::encode(&body).expect("nonce overflow");
    eprintln!(
        "opening {:?}, logical {}, compact {}, siblings {:?}",
        start.elapsed(),
        body.len(),
        proof.len(),
        sizes
    );
    assert_eq!(compact_wire::decode(&proof).unwrap(), body);
    if let Some(dir) = std::env::var_os("OPENING_FIXTURE") {
        let dir = std::path::Path::new(&dir);
        std::fs::write(dir.join("compact.bin"), &proof).unwrap();
        std::fs::write(dir.join("logical.bin"), &body).unwrap();
    }
    let start = Instant::now();
    let capture = signed::Capture(&o, std::sync::Mutex::new(vec![]));
    assert!(verify(&capture, &w, target, &proof).is_some());
    if let Some(dir) = std::env::var_os("OPENING_FIXTURE") {
        let mut bytes = vec![];
        for (q, d) in capture.1.into_inner().unwrap() {
            bytes.extend_from_slice(&(q.len() as u64).to_le_bytes());
            bytes.extend(q);
            bytes.extend(d);
        }
        std::fs::write(std::path::Path::new(&dir).join("opening.trace"), bytes).unwrap();
    }
    eprintln!("dense reference replay {:?}", start.elapsed());
    for j in [0, 32, wire::L0_START, wire::L1, wire::L2, proof.len() - 1] {
        proof[j] ^= 1;
        assert!(verify(&o, &w, target, &proof).is_none());
        proof[j] ^= 1;
    }
    assert!(verify(&o, &w, target, &proof[..proof.len() - 1]).is_none());
    assert!(verify(&o, &w, target + E::ONE, &proof).is_none());
    eprintln!("eight negative checks passed");
}
