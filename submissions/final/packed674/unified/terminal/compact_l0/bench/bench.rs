// Included inside the staged fast11 tree module.
pub fn bench() {
    parallel::set_num_threads(8);
    parallel::init();
    let _guard = verifier::subdomain::enter(true);
    let o = oracle::Local::keyed(&[7; 32]);
    let mut x = 739391u64;
    let mut word = || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    // Two inputs. Within each pair, the full and compact trees use identical coefficients.
    for keep in [192, 176] {
        let f: Vec<_> = (0..16 << LEVELS[0].log_k)
            .map(|j| {
                if j % 16 < keep / 16 {
                    E::new(word(), word())
                } else {
                    E::ZERO
                }
            })
            .collect();
        if let Some(dir) = std::env::args().nth(1) {
            if keep == 256 - placement::SUFFIX {
                fixture(&o, &f, &dir);
            }
            continue;
        }
        let mut roots = [None; 2];
        for run in 0..6 {
            let variant = [0, 1, 1, 0, 0, 1][run];
            let bytes = [256, keep][variant];
            let start = Instant::now();
            let tree = build_width(&o, 0, &f, bytes);
            let elapsed = start.elapsed();
            let root = tree.nodes[1];
            assert_eq!(*roots[variant].get_or_insert(root), root);
            let pos = [0, 1, 7, 8, 32767, 32768, N[0] / 2, N[0] - 1];
            let rows = tree.opened_rows(0, &pos);
            for (p, row) in pos.into_iter().zip(rows) {
                let mut data = vec![];
                row_bytes(&row, &mut data);
                assert!(data[keep..].iter().all(|&b| b == 0));
                data.truncate(bytes);
                header(&mut data, 0, leaf(0, p));
                assert_eq!(tree.nodes[leaf(0, p)], o.ask(&data));
            }
            println!(
                "{keep},{bytes},{run},{:.6},{:02x}{:02x}{:02x}{:02x}",
                elapsed.as_secs_f64(),
                root[0],
                root[1],
                root[2],
                root[3]
            );
        }
        assert_ne!(roots[0], roots[1]);
    }
}

struct Recorder<'a>(&'a dyn Oracle, std::sync::Mutex<fs6::Trace>);
impl Oracle for Recorder<'_> {
    fn name(&self) -> &'static str {
        "L0 recorder"
    }
    fn ask(&self, q: &[u8]) -> Digest {
        let d = self.0.ask(q);
        // The domain sampler runs outside Layer.check in Lean.
        if q.len() != 16 {
            self.1.lock().unwrap().push((q.to_vec(), d));
        }
        d
    }
}

struct Service<'a>(&'a dyn Oracle);
impl Oracle for Service<'_> {
    fn name(&self) -> &'static str {
        "local service adapter"
    }
    fn ask(&self, q: &[u8]) -> Digest {
        self.0.ask(q)
    }
    fn wide_conns(&self) -> Option<usize> {
        Some(8)
    }
}

fn fixture(o: &dyn Oracle, f: &[E], dir: &str) {
    let n = leaf_bytes(0);
    assert!(matches!(n, 176 | 192));
    assert_eq!((leaf_bytes(1), leaf_bytes(2)), (256, 256));
    let tree = build(o, 0, f);
    let pos = [
        0, 1, 7, 8, 32767, 32768, 32769, 65535, 65536, 65537, 1234567, 2222222, 4194304, 5432100,
        7777777, 8388607, 0,
    ];
    let rows = tree.opened_rows(0, &pos);
    let mut proof = tree.open(0, &pos, &rows);
    let root = tree.nodes[1];
    drop(tree);
    let fold = b::Folded {
        polynomial: vec![],
        weight: vec![],
        claim: E::ZERO,
        checks: vec![],
        challenges: vec![(E::ONE, E::ONE); 4],
    };
    let capture = Recorder(o, Default::default());
    let verify = |proof: &[u8]| {
        let (mut data, mut paths) = proof.split_at(256 * pos.len());
        check(&capture, 0, &pos, root, &fold, &[], &mut data, &mut paths).is_some()
            && data.is_empty()
            && paths.is_empty()
    };
    assert!(verify(&proof));
    let trace = std::mem::take(&mut *capture.1.lock().unwrap());
    let mut packet = root.to_vec();
    for p in pos {
        packet.extend_from_slice(&(p as u32).to_le_bytes());
    }
    packet.extend_from_slice(&(proof.len() as u32).to_le_bytes());
    packet.extend_from_slice(&proof);
    for (j, (q, d)) in trace.into_iter().enumerate() {
        assert_eq!(q.len(), if j < pos.len() { n + 5 } else { 69 });
        packet.push(q.len() as u8);
        packet.extend(q);
        packet.extend(d);
    }
    for j in [0, n, 255, proof.len() - 1] {
        proof[j] ^= 1;
        assert!(!verify(&proof));
        proof[j] ^= 1;
    }
    let service_tree = build(&Service(o), 0, f);
    assert_eq!(service_tree.nodes[1], root);
    assert_eq!(service_tree.open(0, &pos, &rows), proof);
    std::fs::write(std::path::Path::new(dir).join(format!("l0-{n}.bin")), packet).unwrap();
}
