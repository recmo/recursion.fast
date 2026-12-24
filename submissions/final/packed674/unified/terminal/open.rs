use crate::format;
use primitives::transcript::ProverState;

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
    assert!(format::sig_ok(
        &vk,
        &format::trace_digest(&packet.tr),
        &packet.sig
    ));
    let mut q = vec![0; stack::WORDS];
    let inputs = stack::write(&mut q, packet, vk, statement);
    let matrix = typed::Matrix::decode(matrix);
    let witness = matrix
        .build(&mut q, &packet.pi)
        .expect("invalid terminal typed witness");
    let low = stack::embed(&q);
    let header: Vec<_> = witness
        .public
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect();
    assert_eq!(header.len(), 840);

    let _guard = verifier::subdomain::enter(true);
    let mut tr = Transcript::start(oracle, &header).forbid(vec![16, 69, 261]);
    let bound = bind(&mut tr, commit(oracle, &low));
    assert_eq!((tr.pending(), tr.body_len(), tr.trace_len()), (96, 136, 32));
    let mut ps = ProverState::v6(tr);
    let claims = sponge_gkr::prove(&mut ps, &inputs, &q);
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
    tr.absorb_e(&ts[1..].iter().map(|x| x.to_limbs()).collect::<Vec<_>>());
    tr.bind();
    let mut cs = vec![tr.ground_t(1350901668993603)];
    cs.extend(tr.draws(12));
    let cs: Vec<_> = cs.into_iter().map(E::from_limbs).collect();
    let scales = std::array::from_fn(|k| cs[12] * cs[k / 8] * cs[4 + k % 8]);
    let mut w = sponge::typed_weights(&row.ry);
    if row.scale == E::ZERO {
        w.fill(E::ZERO);
    }
    assert_eq!(sponge::dot(&w, &low), row.private);
    sponge::batch(&mut w, &sp, &row.ry, mu, &scales);
    let target = row.private + ts.into_iter().zip(scales).map(|(x, y)| x * y).sum::<E>();
    assert_eq!(sponge::dot(&w, &low), target);
    let opening = tr.body_len();
    assert_eq!(opening, 136 + 7224 - 840);
    assert_eq!(tr.trace_len(), 211);
    let state = tr.state();
    let initial = (bound.commitment.tree.nodes[1], bound.samples.clone());
    let prefix = tr.packed_trace();
    let sizes = open(tr, bound, &w, target);
    let (body, _) = ps.into_v6();
    let front = front::pack(&[header.as_slice(), &body[136..opening]].concat())
        .expect("front nonce overflow");
    assert_eq!(front.len(), wire::FRONT);
    let interleaved = [front.as_slice(), &body[..136], &body[opening..]].concat();
    let pi = wire::paths_last(&interleaved, sizes, wire::FRONT);
    // The prover makes many queries to construct the commitment. Sign
    // only those read by the verifier, in its exact query order.
    let capture = signed::Capture(oracle, std::sync::Mutex::new(prefix));
    let rd = Reader {
        o: &capture,
        body: &pi[wire::FRONT + wire::SEED..],
        state,
        pending: vec![],
    };
    read_opening(rd, initial, &w, target).expect("terminal opening self-check");
    (pi, capture.1.into_inner().unwrap())
}
