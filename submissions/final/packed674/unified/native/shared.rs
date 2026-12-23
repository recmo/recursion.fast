//! Shared two-level argument. The two reductions write to one Transcript.
//! Their claims use local 21-bit stack indices. Only the opener embeds them
//! into the 22-bit stack. Signing belongs to the caller, after finish().
use fs6::{Digest, Oracle, Trace, Transcript, codec, merkle, oracle};
use pcs::open6::Deferred;
use primitives::field::{F64, F128};
use primitives::multilinear::{eq_table, mle_eval_pair_par};
use primitives::transcript::ProverState;
use r3core::claim::{PClaim, RingMap, Weight, batch_scales, claim_count};
use std::sync::Mutex;
use verifier::{K, Subspace};

const ROW_LOG: usize = 14;
const STACK_LOG: usize = 22;
const PAD_LANES: usize = 256;
const CAP: usize = 64;
const WIDTH: usize = 194;
const HALF: usize = 1 << 21;

include!("arithmetic.rs");

fn e([a, b]: fs6::E) -> F128 {
    F128::new(a, b)
}

fn send(tr: &mut Transcript, xs: &[F128]) {
    for x in xs {
        tr.absorb_e(&[[x.c0, x.c1]]);
    }
}

// D immediately following a chunked cap has no nonce. A bind advances
// the chain with exactly the draw query, also when the buffer is empty.
fn points(tr: &mut Transcript, n: usize) -> [Vec<F128>; 2] {
    std::array::from_fn(|_| {
        (0..n)
            .map(|_| {
                tr.bind();
                e(codec::chi(&tr.state()))
            })
            .collect()
    })
}

fn positions(tr: &mut Transcript, height: u32, count: usize, bits: u32) -> Vec<usize> {
    let mut draws = vec![tr.ground(bits)];
    draws.extend(tr.draws(count.div_ceil(128 / height as usize) - 1));
    merkle::positions(&draws, height, count)
}

// UnifiedLadder.lane orders active columns in reverse. Omitted lanes are
// zero polynomials. Never silently commit a projection of a different stack.
fn column(s: usize) -> Option<usize> {
    match s {
        0..98 => Some(193 - s),
        128..192 => Some(95 - (s - 128)),
        192..256 if s & 8 == 0 => Some(31 - ((s - 192) / 16 * 8 + s % 8)),
        _ => None,
    }
}

fn message(stack: &[F64]) -> Vec<F64> {
    assert_eq!(stack.len(), 1 << STACK_LOG);
    let mut m = vec![F64::ZERO; WIDTH << ROW_LOG];
    let mut source = [0; WIDTH];
    for s in 0..PAD_LANES {
        if let Some(i) = column(s) {
            source[i] = s << ROW_LOG;
        } else {
            assert!(
                stack[s << ROW_LOG..(s + 1) << ROW_LOG]
                    .iter()
                    .all(|&x| x == F64::ZERO)
            );
        }
    }
    parallel::chunks_mut(&mut m, WIDTH, |r, row| {
        for (x, &start) in row.iter_mut().zip(&source) {
            *x = stack[start + r];
        }
    });
    m
}

// The encoder retains the message and recomputes queried rows. Only the
// four-ary hash levels survive the encoding pass.
struct Commitment {
    encoded: Deferred,
    width: usize,
    levels: Vec<Vec<Digest>>,
}

impl Commitment {
    fn build(o: &dyn Oracle, msg: &[F64], width: usize, height: usize) -> Self {
        const { assert!(cfg!(target_endian = "little")) };
        let rows = msg.len() / width;
        assert!(rows.is_power_of_two() && rows * width == msg.len());
        assert!(height >= 6 && height % 2 == 0);
        let leaves = Mutex::new(vec![[0; 32]; 1 << height]);
        let encoded = Deferred::encode(
            msg,
            width,
            height - rows.ilog2() as usize,
            &|first, block| {
                assert_eq!(block.len() % width, 0);
                let mut hashes = vec![[0; 32]; block.len() / width];
                o.ask_rows_here(
                    &mut hashes,
                    primitives::cast_slice(block),
                    width * 8,
                    0,
                    width * 8,
                );
                leaves.lock().unwrap()[first..first + hashes.len()].copy_from_slice(&hashes);
            },
        );
        let mut levels = vec![leaves.into_inner().unwrap()];
        while levels.last().unwrap().len() > CAP {
            let prev = levels.last().unwrap();
            let mut next = vec![[0; 32]; prev.len() / 4];
            oracle::batch_rows(o, &mut next, prev.as_flattened(), 128, 0, 128);
            levels.push(next);
        }
        Self {
            encoded,
            width,
            levels,
        }
    }

    fn bind(&self, tr: &mut Transcript) {
        assert_eq!(tr.pending(), 0);
        let cap = self.levels.last().unwrap();
        assert_eq!(cap.len(), CAP);
        for chunk in cap.chunks_exact(16) {
            tr.absorb_cap(chunk);
            tr.bind();
        }
    }

    // Sort only for recomputing rows. The wire and trace retain the exact
    // order of the draws including repeated positions.
    fn open(&self, tr: &mut Transcript, positions: &[usize]) -> Trace {
        let mut unique = positions.to_vec();
        unique.sort_unstable();
        unique.dedup();
        let data = self.encoded.rows(&[], &unique);
        let mut trace = Vec::with_capacity(positions.len() * self.levels.len());
        for &p in positions {
            let start = unique.binary_search(&p).unwrap() * self.width;
            let leaf: &[u8] = primitives::cast_slice(&data[start..start + self.width]);
            tr.write_unabsorbed(leaf);
            trace.push((leaf.to_vec(), self.levels[0][p]));
            let mut index = p;
            for pair in self.levels.windows(2) {
                let children = &pair[0][index & !3..(index & !3) + 4];
                for (i, sibling) in children.iter().enumerate() {
                    if i != index % 4 {
                        tr.write_unabsorbed(sibling);
                    }
                }
                index /= 4;
                trace.push((children.as_flattened().to_vec(), pair[1][index]));
            }
        }
        trace
    }
}

pub struct Half {
    pub point: Vec<F128>,
    pub slices: Vec<F128>,
    pub claims: Vec<PClaim>,
}

fn embed(c: &mut PClaim, high: bool) {
    let (offset, mu) = c.weight.block();
    assert!(mu <= 21 && offset < HALF >> mu && !c.dup);
    let base = if high { HALF } else { 0 };
    let off = match &mut c.weight {
        Weight::Point { off, .. }
        | Weight::RingCoef { off, .. }
        | Weight::Dense { off, .. }
        | Weight::SlotRing { off, .. } => off,
        Weight::Points { off, terms, .. } | Weight::PointsDense { off, terms, .. } => {
            for (at, _, _) in terms {
                *at += base;
            }
            off
        }
        Weight::Ring { .. } => panic!("ring slices must be supplied separately"),
    };
    *off += base >> mu;
}

fn ordered_claims(mut claims: Vec<PClaim>, mut tree: Half, mut node: Half) -> Vec<PClaim> {
    assert_eq!(claims.len(), 2);
    for (phase, high, n) in [(&mut tree, true, 12), (&mut node, false, 36)] {
        assert_eq!(phase.point.len(), 21);
        assert_eq!(claim_count(&phase.claims), n);
        assert!(!phase.claims[0].joined);
        for c in &mut phase.claims {
            embed(c, high);
        }
        claims.append(&mut phase.claims);
    }
    // placeRingF inserts rt after the first claim and rs after the
    // thirteenth original claim. Joined pieces share their preceding power.
    let at = claims
        .iter()
        .enumerate()
        .filter(|(_, c)| !c.joined)
        .nth(13)
        .unwrap()
        .0;
    claims.insert(at, PClaim::ring("node", 0, node.point, node.slices, 1));
    claims.insert(1, PClaim::ring("tree", 1, tree.point, tree.slices, 0));
    assert_eq!(claim_count(&claims), 52);
    claims
}

pub struct Shared {
    pub tr: ProverState,
    header: Vec<u8>,
    pub stack: Vec<F64>,
    first: Commitment,
    ood: Vec<PClaim>,
}

impl Shared {
    pub fn start(o: &'static dyn Oracle, header: Vec<u8>, stack: Vec<F64>) -> Self {
        assert_eq!(header.len(), 952);
        assert_eq!(&header[..8], b"SUniWH02");
        let mut tr = Transcript::start(o, &header).forbid(vec![128, 512, 1552]);
        let first = Commitment::build(o, &message(&stack), WIDTH, 22);
        first.bind(&mut tr);
        let [z, z2] = points(&mut tr, STACK_LOG);
        let (y, y2) = mle_eval_pair_par(&stack, &z, &z2, 0);
        send(&mut tr, &[y, y2]);
        let ood = vec![
            PClaim::point("ood0", 0, z, y),
            PClaim::point("ood1", 0, z2, y2),
        ];
        Self {
            tr: ProverState::v6(tr),
            header,
            stack,
            first,
            ood,
        }
    }

    pub fn finish(self, tree: Half, node: Half) -> (Vec<u8>, Trace) {
        let Self {
            tr: mut ps,
            mut header,
            stack,
            first,
            ood,
        } = self;
        let tr = ps.chain().unwrap();
        let claims = ordered_claims(ood, tree, node);
        tr.bind();
        let mut challenges = vec![e(tr.ground(17))];
        challenges.extend(tr.draws(32).into_iter().map(e));
        let maps = [
            RingMap::from_draws(&challenges[..16]),
            RingMap::from_draws(&challenges[16..32]),
        ];
        let (w, mut claim) = batched_weight(&claims, challenges[32], &maps);
        let mut f = vec![F128::ZERO; stack.len()];
        parallel::chunks_mut(&mut f, PAD_LANES, |r, row| {
            for (s, x) in row.iter_mut().enumerate() {
                *x = F128::from(stack[(s << ROW_LOG) + r]);
            }
        });
        drop(stack);
        let mut d = Dense {
            f,
            w,
            stride: PAD_LANES,
        };
        assert_eq!(d.claim(), claim, "unified batch mismatch");
        rounds(tr, &mut d, &mut claim, 8);
        let high = d.f.split_off(1 << ROW_LOG);
        assert_eq!(high.len(), 8);
        send(tr, &high);
        tr.bind();
        let second = Commitment::build(tr.oracle(), primitives::cast_slice(&d.f), 64, 20);
        second.bind(tr);
        let [z, z2] = points(tr, ROW_LOG).map(|x| eq_table(&x));
        let y = dot(&z, &d.f);
        let y2 = dot(&z2, &d.f);
        send(tr, &[y, y2]);
        let p = positions(tr, 22, 27, 21);
        let lam = e(tr.ground(16));
        let one = (tr.trace_len(), first.open(tr, &p));
        drop(first);
        let square = lam * lam;
        claim += lam * y + square * y2;
        for i in 0..d.w.len() {
            d.w[i] += lam * z[i] + square * z2[i];
        }
        let mut power = square * lam;
        let sub = Subspace::new(ROW_LOG);
        for index in p {
            let basis = novel_basis(&sub.at(K(index as u64)), d.w.len());
            for ((w, &f), b) in d.w.iter_mut().zip(&d.f).zip(basis) {
                let term = power.mul_base(F64(b.0));
                *w += term;
                claim += term * f;
            }
            power *= lam;
        }
        d.stride = 32;
        assert_eq!(claim, d.claim());
        rounds(tr, &mut d, &mut claim, 5);
        assert_eq!(d.f.len(), 517);
        send(tr, &d.f);
        tr.bind();
        let p2 = positions(tr, 20, 20, 20);
        let two = (tr.trace_len(), second.open(tr, &p2));
        d.f.truncate(512);
        tail(tr, d.f, d.w, claim);
        assert_eq!(tr.pending(), 0);
        let (body, mut trace) = ps.into_v6();
        header.extend(body);
        // Insert from back to front so indices count chain queries only.
        for (i, openings) in [two, one] {
            trace.splice(i..i, openings);
        }
        assert_eq!(header.len(), 166408);
        assert_eq!(trace.len(), 1585);
        assert_eq!(
            trace.iter().map(|(q, _)| q.len() + 40).sum::<usize>(),
            278999
        );
        (header, trace)
    }
}

fn dot(x: &[F128], y: &[F128]) -> F128 {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(F128::ZERO, |s, (&a, &b)| s + a * b)
}

fn rounds(tr: &mut Transcript, d: &mut Dense, claim: &mut F128, n: usize) {
    for _ in 0..n {
        let xf = d.xf();
        let table = d.table(&xf);
        send(tr, &table);
        let r = FoldRound {
            alpha: e(tr.ground(16)),
            beta: e(tr.draw()),
        };
        *claim = r.next_claim(*claim, &table);
        d.fold(&xf, r);
    }
    assert_eq!(d.stride, 1);
    assert_eq!(*claim, d.claim());
}

fn tail(tr: &mut Transcript, mut f: Vec<F128>, mut w: Vec<F128>, mut claim: F128) {
    assert_eq!((f.len(), w.len()), (512, 512));
    for _ in 0..9 {
        let (mut c0, mut c2) = (F128::ZERO, F128::ZERO);
        for (x, y) in f.chunks_exact(2).zip(w.chunks_exact(2)) {
            c0 += x[0] * y[0];
            c2 += (x[0] + x[1]) * (y[0] + y[1]);
        }
        send(tr, &[c0, c2]);
        let r = e(tr.ground(2));
        claim = c0 + r * (claim + c2) + r * r * c2;
        for v in [&mut f, &mut w] {
            for i in 0..v.len() / 2 {
                v[i] = v[2 * i] + r * (v[2 * i] + v[2 * i + 1]);
            }
            v.truncate(v.len() / 2);
        }
    }
    assert_eq!(claim, f[0] * w[0]);
}
