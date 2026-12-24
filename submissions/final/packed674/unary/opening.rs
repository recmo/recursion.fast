//! Development PCS for the compact unary input alone. This checks an evaluation
//! of the committed input. It does not check the recursive verifier circuit.
use fs6::{Digest, Oracle, Transcript, codec, oracle};
use primitives::field::{F64, F128 as E};
use r3core::open6::balanced::{
    self as b, Block, Level, domain,
    reader::{Reader, cap, dot},
};
use std::time::Instant;

mod tree;

const K: usize = 512;
const N: [usize; 1] = [K * 256];
const BUDGET: [usize; 1] = [1 << 20];
const fn threshold(price: u64) -> u64 {
    (1895u64 << 53) / price
}
// Experimental schedule inherited from the packed first layer. Its numerical
// certificate is specific to the original dimensions.
const LEVELS: [Level; 1] = [Level {
    log_k: 9,
    height: 17,
    folds: 4,
    queries: 18,
    query_t: 1241277175149,
    row_bytes: 256,
    blocks: &[Block {
        active: &[6, 7, 8, 9],
        seed: threshold(6889),
        fold: &[
            threshold(8286),
            threshold(9846),
            threshold(13152),
            threshold(13267),
        ],
    }],
}];

fn transcript<'a>(o: &'a dyn Oracle, vk: &Digest, c: &Digest) -> Transcript<'a> {
    let hdr = [b"packed674/unary/input/v1".as_slice(), vk, c].concat();
    Transcript::start(o, &hdr).forbid(vec![16, 69, 261])
}

fn weights(o: &dyn Oracle, state: Digest, root: Digest) -> Vec<E> {
    let h = o.ask(&[b"unary/point/v1".as_slice(), &state, &root].concat());
    b::basis(E::from_limbs(codec::chi(&h)), 16 * K)
}

pub fn prove(o: &dyn Oracle, vk: &Digest, c: &Digest, input: &[u64]) -> (E, Vec<u8>) {
    assert_eq!(input.len(), super::witness::WORDS);
    let mut padded = input.to_vec();
    padded.resize(32 * K, 0);
    let f: Vec<_> = padded.chunks_exact(2).map(|p| E::new(p[0], p[1])).collect();
    let tree = tree::build(o, 0, &f);
    let root = tree.nodes[1];
    let mut tr = transcript(o, vk, c);
    let w = weights(o, tr.state(), root);
    let y = dot(&w, &f);
    tr.absorb_cap(&[root]);
    tr.absorb_e(&[y.to_limbs()]);
    let l = &LEVELS[0];
    let samples = b::seed_block(&mut tr, &l.blocks[0], l.folds, &f);
    let folded = b::prove_folds(&mut tr, l, f, w, y, samples);
    for a in &folded.polynomial {
        tr.absorb_e(&[a.to_limbs()]);
    }
    tr.bind();
    let (nonce, pos, _) = tree::choose(o, 0, tr.state());
    tr.absorb_k(&[nonce]);
    tr.bind();
    let rows = tree.opened_rows(0, &pos);
    tr.write_unabsorbed(&tree.open(0, &pos, &rows));
    (y, tr.finish().0)
}

pub fn verify(o: &dyn Oracle, vk: &Digest, c: &Digest, body: &[u8]) -> Option<E> {
    let l = &LEVELS[0];
    let mut rd = Reader {
        o,
        body,
        state: transcript(o, vk, c).state(),
        pending: vec![],
    };
    let root = cap(&mut rd)?;
    let w = weights(o, rd.state, root);
    let y = rd.word()?;
    let samples = rd.seed(l)?;
    let folded = rd.rounds(l, w, y, samples)?;
    let poly = (0..K + l.folds)
        .map(|_| rd.word())
        .collect::<Option<Vec<_>>>()?;
    rd.state = o.ask(&[rd.state.as_slice(), &rd.pending].concat());
    rd.pending.clear();
    rd.group(l.query_t)?;
    let (pos, _) = tree::positions(o, 0, rd.state);
    let (mut data, mut paths) = rd.body.split_at_checked(l.row_bytes * l.queries)?;
    let rows = tree::check(o, 0, &pos, root, &folded, &poly, &mut data, &mut paths)?;
    (data.is_empty()
        && paths.is_empty()
        && dot(&folded.weight, &poly) == folded.claim
        && folded.checks.iter().all(|s| s.target == s.evaluate(&poly))
        && rows
            .iter()
            .all(|&(x, v)| dot(&b::basis(E::from(x), poly.len()), &poly) == v))
    .then_some(y)
}
