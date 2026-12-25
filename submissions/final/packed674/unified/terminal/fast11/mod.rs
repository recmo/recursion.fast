#![allow(dead_code)]
//! Terminal prover for the 17/11/9 first-eligible profile.
use fs6::{Digest, Oracle, Transcript, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{
    self as b, Block, Level,
    reader::{Reader, cap, dot},
};
use std::time::Instant;

mod batch;
mod bridge;
mod compact_wire;
mod front;
mod layout;
mod placement;
mod signed;
mod sponge;
mod sponge_gkr;
mod stack;
mod tree;
mod typed;
mod typed_sum;
mod wire;
const N: [usize; 3] = [1 << 23, 1 << 23, 12 << 18];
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
        17,
        267698353477,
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
        23,
        11,
        917411716447,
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
        9,
        1053867546472,
        &[Block {
            active: &[6, 7, 8, 9],
            seed: threshold(11),
            fold: &[threshold(15), threshold(17), threshold(23), threshold(30)],
        }],
    ),
];
include!("opening.rs");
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
    assert_eq!(header.len(), 840);

    let _guard = verifier::subdomain::enter(true);
    let mut tr = Transcript::start(oracle, &header).forbid(vec![16, 69, 261]);

    let phase = Instant::now();
    let bound = bind(&mut tr, commit(oracle, &low));
    eprintln!("Initial commitment and seed {:?}", phase.elapsed());
    let phase = Instant::now();
    assert_eq!((tr.pending(), tr.body_len(), tr.trace_len()), (96, 136, 32));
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

    let opening = tr.body_len();
    assert_eq!(opening, 136 + front::LOGICAL - 840);
    assert_eq!(tr.trace_len(), 197 + batch::QUERIES);
    let state = tr.state();
    let initial = (bound.commitment.tree.nodes[1], bound.samples.clone());
    let prefix = tr.packed_trace();
    eprintln!("Typed reduction and batching {:?}", phase.elapsed());
    let sizes = open(tr, bound, &w, target);
    let (body, _) = ps.into_v6();
    let front = front::pack(&[header.as_slice(), &body[136..opening]].concat())
        .expect("front nonce overflow");
    assert_eq!(front.len(), wire::FRONT);
    let interleaved = [front.as_slice(), &body[..136], &body[opening..]].concat();
    let pi = wire::paths_last(&interleaved, sizes, wire::FRONT);
    // The prover makes many queries to construct the commitment. Sign
    // only those read by the verifier, in its exact query order.

    let transport = compact_wire::encode(&pi).unwrap();
    debug_assert_eq!(compact_wire::decode(&transport).as_ref(), Some(&pi));
    eprintln!(
        "logical {} sparse {} paths {:?}",
        pi.len(),
        transport.len(),
        sizes
    );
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
pub fn restore_wire(pi: &[u8]) -> Option<Vec<u8>> {
    compact_wire::decode(pi)
}

mod domain {
    use super::{F64, LEVELS};
    use fs6::{Digest, Oracle, oracle};

    fn prefix(level: usize) -> Option<[u8; 8]> {
        LEVELS.get(level)?;
        let mut p = *b"BEEPv1D\0";
        p[7] = level as u8;
        Some(p)
    }
    fn lane(d: &Digest, j: usize) -> F64 {
        F64(u64::from_le_bytes(d[8 * j..8 * j + 8].try_into().unwrap()))
    }

    pub fn query(level: usize, index: usize) -> Option<[u8; 16]> {
        if index >= 1 << LEVELS.get(level)?.height {
            return None;
        }
        let mut q = [0; 16];
        q[..8].copy_from_slice(&prefix(level)?);
        q[8..].copy_from_slice(&((index / 4) as u64).to_le_bytes());
        Some(q)
    }

    /// The caller records just these queries and answers in the verification trace.
    pub fn point(o: &dyn Oracle, level: usize, index: usize) -> Option<(F64, [u8; 16], Digest)> {
        let q = query(level, index)?;
        let d = oracle::ask(o, &q);
        Some((lane(&d, index % 4), q, d))
    }

    /// Block-aligned prover path. Keep oracle scratch bounded even for a
    /// whole level. Never resample collisions or map points into a subfield.
    pub fn fill(o: &dyn Oracle, level: usize, start: usize, out: &mut [F64]) -> Option<()> {
        let p = prefix(level)?;
        if start % 4 != 0
            || out.len() % 4 != 0
            || start.checked_add(out.len())? > 1 << LEVELS[level].height
        {
            return None;
        }
        const GROUPS: usize = 32768;
        let mut digests = vec![[0; 32]; GROUPS.min(out.len() / 4)];
        for (i, chunk) in out.chunks_mut(4 * GROUPS).enumerate() {
            let ds = &mut digests[..chunk.len() / 4];
            oracle::batch_nonces(o, &p, (start / 4 + i * GROUPS) as u64, ds);
            for (row, d) in chunk.chunks_exact_mut(4).zip(ds) {
                for (j, x) in row.iter_mut().enumerate() {
                    *x = lane(d, j);
                }
            }
        }
        Some(())
    }

    #[test]
    fn balanced_domain() {
        let o = oracle::Local::keyed(&[0x95; 32]);
        for (i, l) in LEVELS.iter().enumerate() {
            let n = 1 << l.height;
            assert!(query(i, n).is_none());
            assert_ne!(query(i, 0), query((i + 1) % 3, 0));
            for start in [0, n - 12] {
                let mut xs = [F64::ZERO; 12];
                fill(&o, i, start, &mut xs).unwrap();
                for (j, x) in xs.iter().enumerate() {
                    let (y, q, d) = point(&o, i, start + j).unwrap();
                    assert_eq!(x.0, y.0);
                    assert_eq!(o.ask(&q), d);
                    assert_eq!(q[7], i as u8);
                    assert_eq!(
                        u64::from_le_bytes(q[8..].try_into().unwrap()) as usize,
                        (start + j) / 4
                    );
                }
            }
        }
        assert!(query(3, 0).is_none());
    }
}
