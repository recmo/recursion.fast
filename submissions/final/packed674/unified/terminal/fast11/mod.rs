#![allow(dead_code)]
//! Terminal prover for the 17/11/9 first-eligible profile.
use fs6::{Digest, Oracle, Transcript, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{
    self as b,
    reader::{Reader, cap, dot},
};
use std::time::Instant;

mod batch;
mod bridge;
mod compact_wire;
mod domain;
mod front;
mod layout;
mod placement;
mod profile;
mod signed;
mod sponge;
mod sponge_gkr;
mod stack;
mod tree;
mod typed;
mod typed_sum;
mod wire;
use profile::{LEVELS, N, QUERY_BITS, ROW, SUFFIX, threshold};

include!("opening.rs");
use crate::format;
use primitives::transcript::ProverState;

// Hooks for the standalone sparse prover driver.
pub fn restore_wire(pi: &[u8]) -> Option<Vec<u8>> {
    compact_wire::decode(pi)
}

pub fn front_fixture(path: &str) {
    front::fixture(path);
}

pub fn prove(
    oracle: &'static dyn Oracle,
    packet: &format::Signed,
    vk: Digest,
    statement: Digest,
    matrix: &[u8],
) -> (Vec<u8>, fs6::Trace) {
    // stack::write constructs the authentication rows and checks the
    // recovered WOTS/Merkle root against vk, including the trace digest.
    let mut q = vec![0; stack::WORDS];
    let inputs = stack::write(&mut q, packet, vk, statement);
    let matrix = typed::Matrix::decode(matrix);
    let witness = matrix
        .build(&mut q, &packet.pi)
        .expect("invalid terminal typed witness");
    let (matrix, witness) = placement::project(matrix, witness, &mut q);
    let low = stack::embed(&q);
    let header: Vec<_> = witness
        .public
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect();
    assert_eq!(header.len(), wire::HEADER);

    let _guard = verifier::subdomain::enter(true);
    let mut tr =
        Transcript::start(oracle, &header).forbid(vec![16, 69, tree::leaf_bytes(0) + 5, ROW + 5]);

    let phase = Instant::now();
    let bound = bind(&mut tr, commit(oracle, &low));
    eprintln!("Initial commitment and seed {:?}", phase.elapsed());
    let phase = Instant::now();
    assert_eq!(
        (tr.pending(), tr.body_len(), tr.trace_len()),
        (96, wire::SEED, 32)
    );
    let mut ps = ProverState::v6(tr);
    let claims = sponge_gkr::prove(&mut ps, &inputs, &q);
    eprintln!("Sponge reduction {:?}", phase.elapsed());
    let phase = Instant::now();
    let sp = std::array::from_fn(|i| sponge::Sponge {
        point: &claims[i].point,
        weights: &claims[i].weights,
        value: claims[i].value,
    });
    let row = typed_sum::reduce(&mut ps, &matrix, &witness, &low);
    drop(matrix);
    drop(witness);
    let tr = ps.chain().unwrap();
    let mu = E::from_limbs(tr.ground_t(1u64 << 62));
    let ts = sponge::evaluations(&low, &sp, &row.ry, mu);
    let (scales, value) = batch::reduce(tr, ts);
    let mut w = sponge::typed_weights(&row.ry);
    if row.scale == E::ZERO {
        w.fill(E::ZERO);
    }
    debug_assert_eq!(sponge::dot(&w, &low), row.private);
    sponge::batch(&mut w, &sp, &row.ry, mu, &scales);
    let target = row.private + value;
    debug_assert_eq!(sponge::dot(&w, &low), target);

    assert_eq!(tr.body_len(), wire::OPENING);
    assert_eq!(tr.trace_len(), 197 + batch::QUERIES);
    let state = tr.state();
    let initial = (bound.commitment.tree.nodes[1], bound.samples.clone());
    let prefix = tr.packed_trace();
    eprintln!("Typed reduction and batching {:?}", phase.elapsed());
    let sizes = open(tr, bound, &w, target);
    let (body, _) = ps.into_v6();
    let pi = wire::assemble(&header, &body, sizes);
    let transport = compact_wire::encode(&pi).expect("invalid terminal proof layout");
    eprintln!(
        "logical {} sparse {} paths {sizes:?}",
        pi.len(),
        transport.len()
    );

    // Sign only the verifier's queries, in its exact query order.
    let capture = signed::Capture(oracle, std::sync::Mutex::new(prefix));
    let rd = Reader {
        o: &capture,
        body: &pi[wire::FRONT + wire::SEED..],
        state,
        pending: vec![],
    };
    read_opening(rd, initial, &w, target).expect("terminal opening self-check");
    (transport, capture.1.into_inner().unwrap())
}
