//! Produce a single unsigned argument. The caller signs the returned trace once.
use crate::{checkpoint::Children, keccak::Digest, shared::Shared, sponge, tree, typed, witness};
use std::path::Path;

pub fn prove(
    oracle: &'static dyn fs6::Oracle,
    children: &Children,
    vk: Digest,
    xs: &[u8],
    setup: &Path,
) -> (Vec<u8>, fs6::Trace) {
    let w = witness::build(children, vk, xs, setup);
    let root = w.header[168..200].try_into().unwrap();
    let mut shared = Shared::start(oracle, w.header.clone(), w.stack);
    let tree = tree::reduce(&mut shared.tr, &shared.stack[1 << 21..], &root);
    let mut node = sponge::reduce(&mut shared.tr, &shared.stack[..1 << 21]);
    node.claims
        .extend(typed::reduce(&mut shared.tr, &w.header, &w.z, setup));
    shared.finish(tree, node)
}

/// Sign exactly the transcript consumed by the two statement checks.
/// The callback accepts the same query slices and returns the same
/// answers and signature as the runner's Service::sign.
pub fn prove_signed(
    oracle: &'static dyn fs6::Oracle,
    children: &Children,
    vk: Digest,
    xs: &[u8],
    setup: &Path,
    sign: impl FnOnce(&[&[u8]]) -> (Vec<Digest>, crate::format::Sig),
) -> crate::format::Signed {
    use crate::format::{Signed, sig_ok, trace_digest};
    let (pi, tr) = prove(oracle, children, vk, xs, setup);
    assert_eq!(pi.len(), 166408);
    assert_eq!(tr.len(), 1585);
    let queries: Vec<_> = tr.iter().map(|(q, _)| q.as_slice()).collect();
    let (answers, sig) = sign(&queries);
    assert!(answers.iter().eq(tr.iter().map(|(_, a)| a)));
    assert!(sig_ok(&vk, &trace_digest(&tr), &sig));
    Signed { pi, tr, sig }
}
