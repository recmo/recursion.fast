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
    Bound {
        commitment,
        samples,
    }
}
fn open(tr: &mut Transcript, bound: Bound, weights: &[E], target: E) -> [usize; 3] {
    let mut path_sizes = [0; 3];
    let o = tr.oracle();
    let Bound {
        commitment: Commitment {
            mut f,
            tree: mut cur,
        },
        mut samples,
    } = bound;
    let columns = bridge::weights(weights);
    let a = bridge::answers(&columns, &f);
    tr.absorb_e(&a.map(E::to_limbs));
    let lambda = E::from_limbs(tr.ground_t(threshold(4)));
    let (mut w, mut claim) = bridge::batch(&columns, target, a, lambda);
    debug_assert_eq!(dot(&w, &f), claim);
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
        path_sizes[i] = payload.len() - tree::opening_bytes(i) * l.queries;
        let bound = if i < 2 { l.row_bytes * l.queries } else { 0 };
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
        debug_assert_eq!(dot(&w, &f), claim);
    }
    path_sizes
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
    let (fixed, mut paths) = rd
        .body
        .split_at_checked(wire::FIXED - wire::FRONT - wire::SEED)?;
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
                .extend_from_slice(rd.body.get(..l.row_bytes * l.queries)?);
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
