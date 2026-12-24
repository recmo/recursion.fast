#[test]
fn lane_order() {
    let labels: Vec<usize> = (0..256).filter_map(column).collect();
    assert_eq!(labels, (0..194).rev().collect::<Vec<_>>());
    assert_eq!(column(128 + 71), Some(24));
    assert_eq!(column(128 + 72), None);
    assert_eq!(column(128 + 119), Some(0));
    assert_eq!(column(98), None);
}

#[test]
fn four_ary() {
    let o = oracle::Local::keyed(&[7; 32]);
    let msg = (0..(16 * 194)).map(|i| F64(7 * i + 3)).collect::<Vec<_>>();
    let mut tr = Transcript::start(&o, b"example").forbid(vec![128, 512, 1552]);
    let t = Commitment::build(&o, &msg, 194, 10);
    t.bind(&mut tr);
    let pos = [1023, 0, 3, 2, 1, 0, 17, 127];
    let trace = t.open(&mut tr, &pos);
    let (body, chain) = tr.finish();
    assert_eq!(chain.len(), 6);
    assert_eq!(body.len(), 2048 + pos.len() * (1552 + 192));
    assert_eq!(trace.len(), 3 * pos.len());
    for (q, a) in chain.iter().chain(&trace) {
        assert_eq!(o.ask(q), *a);
    }
    for (i, &p) in pos.iter().enumerate() {
        let path = &trace[3 * i..3 * i + 3];
        let mut offset = 2048 + i * (1552 + 192);
        assert_eq!(path[0].0, &body[offset..offset + 1552]);
        offset += 1552;
        for l in 0..2 {
            for j in 0..4 {
                let x = &path[l + 1].0[32 * j..32 * (j + 1)];
                if j == (p >> (2 * l)) % 4 {
                    assert_eq!(x, path[l].1);
                } else {
                    assert_eq!(x, &body[offset..offset + 32]);
                    offset += 32;
                }
            }
        }
        let top = 32 * (p >> 4);
        assert_eq!(path[2].1, &body[top..top + 32]);
    }
}

// Exercise the entire PCS on nonzero, sparse stacks with true point and
// slice claims. The skipped reductions are only message framing in this
// fixture, and the complete verifier is required to reject the fixture.
#[test]
#[ignore = "full 22-bit PCS with keyed hash"]
fn opening_fixture() {
    parallel::set_num_threads(1);
    let o = oracle::Local::keyed(&[7; 32]);
    let mut hdr = vec![0; 952];
    hdr[..8].copy_from_slice(b"SUniWH02");
    hdr[8..40].copy_from_slice(&keccak256::hash(&[b"N".as_slice(), &[0; 64]].concat()));
    hdr[40..72].copy_from_slice(&keccak256::hash(
        &[b"L".as_slice(), &[0; 32], &(1u64 << 17).to_le_bytes()].concat(),
    ));
    hdr[920..].copy_from_slice(&[
        2, 17, 22, 194, 8, 5, 22, 20, 6, 6, 27, 20, 21, 20, 16, 16, 17, 16, 2, 2, 24, 12, 8, 44, 0,
        0, 0, 0, 0, 0, 0, 0,
    ]);
    let mut stack = vec![F64::ZERO; 2 * HALF];
    for s in 0..256 {
        if column(s).is_some() {
            for i in [0, 1, 7, 271, 4096, 16383] {
                stack[(s << 14) + i] = F64((s * 117 + i + 1) as u64);
            }
        }
    }
    let half = |n: usize, word: u64| {
        let point = vec![F128::ZERO; 21];
        let slices = (0..64).map(|i| F128::new((word >> i) & 1, 0)).collect();
        let claims = (0..n)
            .map(|_| PClaim::point("fixed", 0, point.clone(), F128::new(word, 0)))
            .collect();
        Half {
            point,
            slices,
            claims,
        }
    };
    let o = Box::leak(Box::new(o));
    let mut shared = Shared::start(o, hdr, stack);
    let tr = shared.tr.chain().unwrap();
    let phases: &[(char, usize)] = include!("phases.rs");
    for &(op, n) in phases {
        match op {
            'K' => tr.absorb_k(&vec![0; n]),
            'E' => tr.absorb_e(&vec![[0, 0]; n]),
            'G' => {
                tr.ground(n as u32);
            }
            'D' => {
                tr.draws(n);
            }
            _ => panic!(),
        }
    }
    let (pi, tr) = shared.finish(half(12, 128 * 117 + 1), half(36, 1));
    let expected: Vec<usize> = include_str!("lengths.txt")
        .lines()
        .map(|x| x.parse().unwrap())
        .collect();
    assert_eq!(tr.iter().map(|x| x.0.len()).collect::<Vec<_>>(), expected);
    let mut fixture = pi;
    for (q, a) in tr {
        assert_eq!(o.ask(&q), a);
        fixture.extend_from_slice(&(q.len() as u64).to_le_bytes());
        fixture.extend_from_slice(&q);
        fixture.extend_from_slice(&a);
    }
    if let Some(path) = std::env::var_os("UNIFIED_FIXTURE") {
        std::fs::write(path, fixture).unwrap();
    }
}

#[test]
fn shared_scales_and_half_offsets() {
    let point = |label: &str| PClaim::point(label, 0, vec![F128::ZERO; 21], F128::ZERO);
    let half = |n, label| Half {
        point: vec![F128::ZERO; 21],
        slices: vec![F128::ZERO; 64],
        claims: (0..n).map(|_| point(label)).collect(),
    };
    let mut upper = half(12, "upper");
    let mut extra = PClaim::points(
        "joined",
        1,
        4,
        F128::ZERO,
        vec![(18, vec![F128::ZERO], F128::ONE)],
    );
    extra.joined = true;
    upper.claims.insert(1, extra);
    let cs = ordered_claims(vec![point("ood0"), point("ood1")], upper, half(36, "lower"));
    let powers = batch_scales(&cs, F128::new(31, 0));
    assert_eq!(powers[3], powers[4]);
    assert_ne!(powers[4], powers[5]);
    assert_eq!(cs[3].weight.block(), (1, 21));
    assert_eq!(cs[4].weight.block(), ((HALF >> 4) + 1, 4));
    assert!(matches!(&cs[4].weight, Weight::Points { terms, .. } if terms[0].0 == HALF + 18));
    let distinct: Vec<_> = cs.iter().filter(|c| !c.joined).collect();
    assert_eq!(distinct[1].label, "tree");
    assert_eq!(distinct[14].label, "node");
    assert_eq!(distinct[15].label, "upper");
    assert_eq!(distinct[16].weight.block(), (0, 21));
    assert_eq!(distinct[16].label, "lower");
}
