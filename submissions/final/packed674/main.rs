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
struct Commitment {
    f: Vec<E>,
    tree: tree::Tree,
}
struct Bound {
    commitment: Commitment,
    samples: Vec<b::Sample>,
}
fn commit(o: &dyn Oracle, stack: &[u64]) -> Commitment {
    let f = bridge::pack_native(stack);
    let tree = tree::build(o, 0, &f);
    Commitment { f, tree }
}
fn bind(tr: &mut Transcript, commitment: Commitment) -> Bound {
    tr.absorb_cap(&[commitment.tree.nodes[1]]);
    let samples = b::seed_block(tr, &LEVELS[0].blocks[0], 4, &commitment.f);
    Bound { commitment, samples }
}
fn prove(o: &dyn Oracle, stack: &[u64], weights: &[E], target: E) -> Vec<u8> {
    let commitment = commit(o, stack);
    let mut tr = transcript(o, target);
    let bound = bind(&mut tr, commitment);
    let sizes = open(&mut tr, bound, weights, target);
    wire::paths_last(&tr.finish().0, sizes, 0)
}
fn open(tr: &mut Transcript, bound: Bound, weights: &[E], target: E) -> [usize; 3] {
    let mut path_sizes = [0; 3];
    let o = tr.oracle();
    let Bound {
        commitment: Commitment { mut f, tree: mut cur },
        mut samples,
    } = bound;
    let columns = bridge::weights(weights);
    let a = bridge::answers(&columns, &f);
    tr.absorb_e(&a.map(E::to_limbs));
    let lambda = E::from_limbs(tr.ground_t(threshold(4)));
    let (mut w, mut claim) = bridge::batch(&columns, target, a, lambda);
    assert_eq!(dot(&w, &f), claim);
    for (i, l) in LEVELS.iter().enumerate() {
        let mut folded = b::prove_folds(tr, l, f, w, claim, samples);
        let high = folded
            .polynomial
            .split_off(if i == 2 { 0 } else { 1 << l.log_k });
        tr.absorb_e(&high.iter().copied().map(E::to_limbs).collect::<Vec<_>>());
        f = std::mem::take(&mut folded.polynomial);
        let mut next = None;
        samples = vec![];
        if i < 2 {
            let n = tree::build(o, i + 1, &f);
            tr.absorb_cap(&[n.nodes[1]]);
            samples = b::seed_block(tr, &LEVELS[i + 1].blocks[0], 4, &f);
            next = Some(n);
        }
        tr.bind();
        let start = Instant::now();
        let (nonce, pos, last) = tree::choose(o, i, tr.state());
        tr.absorb_k(&[nonce]);
        tr.bind();
        for _ in 0..(l.queries - 4).div_ceil(6) {
            tr.bind();
        }
        assert_eq!(last, tr.state());
        let opened = cur.opened_rows(i, &pos);
        let payload = cur.open(i, &pos, &opened);
        path_sizes[i] = payload.len() - (if i == 2 { 240 } else { 256 }) * l.queries;
        let bound = if i < 2 { 256 * l.queries } else { 0 };
        tr.absorb(&payload[..bound]);
        tr.write_unabsorbed(&payload[bound..]);
        eprintln!(
            "L{i} search+open {:?} payload {}",
            start.elapsed(),
            payload.len()
        );
        if i == 2 {
            break;
        }
        let mut rows = vec![];
        for (&p, row) in pos.iter().zip(&opened) {
            let x = domain::point(o, i, p).unwrap().0;
            let fields = row
                .chunks_exact(2)
                .map(|a| E::new(a[0].0, a[1].0))
                .collect::<Vec<_>>();
            rows.push((x, b::fold_row(x, &fields, &folded.challenges).unwrap()));
        }
        let lambda = E::from_limbs(tr.ground_t(threshold(9 + l.queries as u64)));
        (w, claim) = b::switch_claim(
            l,
            folded.weight,
            folded.claim,
            &folded.checks,
            &high,
            &rows,
            lambda,
        )
        .unwrap();
        cur = next.unwrap();
        assert_eq!(dot(&w, &f), claim);
    }
    path_sizes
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
fn read_opening(
    mut rd: Reader,
    (mut root, mut samples): (Digest, Vec<b::Sample>),
    weights: &[E],
    target: E,
) -> Option<()> {
    let o = rd.o;
    // Both the standalone and recursive readers enter immediately after the
    // root and its seed. Siblings are never absorbed into the transcript.
    let (fixed, mut paths) = rd.body.split_at_checked(wire::FIXED - wire::FRONT - wire::SEED)?;
    rd.body = fixed;
    let answers = [rd.word()?, rd.word()?, rd.word()?];
    let lambda = rd.group(threshold(4))?;
    let (mut w, mut claim) = bridge::verify_batch(weights, target, answers, lambda);
    // Differential-test input for the Lean checker, never part of a proof.
    let mut projected = std::env::var_os("CHECK_PROJECTION").map(|path| (path, w.clone()));
    for (i, l) in LEVELS.iter().enumerate() {
        let fold = rd.rounds(l, w, claim, samples)?;
        if let Some((_, values)) = &mut projected {
            for &(alpha, _) in &fold.challenges {
                for j in 0..values.len() / 2 {
                    let x = values[2 * j];
                    values[j] = x + alpha * (x + values[2 * j + 1]);
                }
                values.truncate(values.len() / 2);
            }
        }
        let len = 4 + if i == 2 { 128 } else { 0 };
        let high = (0..len).map(|_| rd.word()).collect::<Option<Vec<_>>>()?;
        let mut next = None;
        samples = vec![];
        if i < 2 {
            next = Some(cap(&mut rd)?);
            samples = rd.seed(&LEVELS[i + 1])?;
        }
        rd.state = o.ask(&[rd.state.as_slice(), &rd.pending].concat());
        rd.pending.clear();
        rd.group(l.query_t)?;
        let (pos, last) = tree::positions(o, i, rd.state);
        rd.state = last;
        if i < 2 {
            rd.pending
                .extend_from_slice(rd.body.get(..256 * l.queries)?);
        }
        let rows = tree::check(o, i, &pos, root, &fold, &high, &mut rd.body, &mut paths)?;
        if i == 2 {
            if let Some((path, values)) = projected {
                assert_eq!(values.len(), 128);
                let mut expected = Vec::new();
                codec::put_e(&mut expected, dot(&values, &high[..128]).to_limbs());
                codec::put_e(&mut expected, target.to_limbs());
                std::fs::write(path, expected).unwrap();
            }
            return (rd.body.is_empty()
                && paths.is_empty()
                && dot(&fold.weight, &high) == fold.claim
                && fold.checks.iter().all(|s| s.target == s.evaluate(&high)))
            .then_some(());
        }
        (w, claim) = b::switch_claim(
            l,
            fold.weight,
            fold.claim,
            &fold.checks,
            &high,
            &rows,
            rd.group(threshold(9 + l.queries as u64))?,
        )?;
        root = next?;
    }
    None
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
