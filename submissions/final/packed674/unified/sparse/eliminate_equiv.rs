// Standalone symbolic check of both directions for the two concrete matrices.
// No prover witness or finite-field sampling is used.
use std::{collections::BTreeMap, fs::read, path::Path};

type Form = BTreeMap<(u8, u32), u128>;
const NONE: u32 = u32::MAX;
fn private(y: u32) -> bool {
    matches!(y / 16384, 0..=16 | 48..=52)
}
fn word(p: &[u8]) -> u32 {
    u32::from_le_bytes(p[..4].try_into().unwrap())
}
fn rows(path: &Path) -> Vec<Vec<(u8, u32, u128)>> {
    let buf = read(path).unwrap();
    assert_eq!(buf.len() % 24, 0);
    let mut out = vec![vec![]; 1 << 20];
    for p in buf.chunks_exact(24) {
        let k = u64::from_le_bytes(p[..8].try_into().unwrap());
        assert!(k < 1 << 43);
        let x = (k >> 2) as usize & ((1 << 20) - 1);
        let coeff = u128::from_le_bytes(p[8..].try_into().unwrap());
        out[x].push(((k as u8 & 3).min(2), (k >> 22) as u32, coeff));
    }
    out
}
fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let dir = Path::new(&args[2]);
    let keep = read(dir.join("keep.bin")).unwrap();
    let recover = read(dir.join("recover.bin")).unwrap();
    assert_eq!((keep.len() % 4, recover.len() % 12), (0, 0));
    let mut mapping = vec![NONE; 1 << 20];
    for (i, p) in keep.chunks_exact(4).enumerate() {
        let y = word(p);
        if y != NONE {
            assert!(private(y) && i < 17 * 16384);
            assert_eq!(mapping[y as usize], NONE);
            mapping[y as usize] = i as u32;
        }
    }
    let map = |y: u32| {
        if private(y) {
            let z = mapping[y as usize];
            assert_ne!(z, NONE);
            z
        } else {
            y
        }
    };
    let mut omit = BTreeMap::new();
    for p in recover.chunks_exact(12) {
        let y = word(p);
        assert!(private(y) && mapping[y as usize] == NONE);
        let mut rhs: Vec<_> = [word(&p[4..]), word(&p[8..])]
            .into_iter()
            .filter(|&z| z != NONE)
            .collect();
        for &z in &rhs {
            map(z);
        }
        rhs.sort_unstable();
        assert!(omit.insert(y, rhs).is_none());
    }
    let mut justified = vec![false; 1 << 20];
    let input = rows(Path::new(&args[1]));
    let output = rows(&dir.join("entries.bin"));
    let path = dir.join("rowmap.bin");
    let perm: Vec<usize> = if path.try_exists().unwrap() {
        let bytes = read(path).unwrap();
        assert_eq!(bytes.len(), 4 * input.len());
        bytes.chunks_exact(4).map(|p| word(p) as usize).collect()
    } else {
        (0..input.len()).collect()
    };
    let mut seen = vec![false; output.len()];
    for (x, orig) in input.iter().enumerate() {
        let target = perm[x];
        assert!(target < output.len() && !seen[target], "invalid row permutation at {x}");
        seen[target] = true;
        let new = &output[target];
        let mut reduced = Form::new();
        let mut raw = Form::new();
        for &(o, y, c) in orig {
            *raw.entry((o, y)).or_default() ^= c;
            if let Some(rhs) = omit.get(&y) {
                for &z in rhs {
                    *reduced.entry((o, map(z))).or_default() ^= c;
                }
            } else {
                *reduced.entry((o, map(y))).or_default() ^= c;
            }
        }
        // Every eliminated cell must follow from a coordinate of an
        // original equation with no multiplicative terms.
        if orig.iter().all(|&(o, _, _)| o == 2) {
            for shift in [0, 64] {
                let mut support = Vec::new();
                let mut unit = true;
                for (&(_, y), &c) in &raw {
                    match (c >> shift) as u64 {
                        0 => (),
                        1 => support.push(y),
                        _ => {
                            unit = false;
                            break;
                        }
                    }
                }
                if unit {
                    for &y in &support {
                        if let Some(rhs) = omit.get(&y) {
                            if support
                                .iter()
                                .copied()
                                .filter(|z| *z != y)
                                .eq(rhs.iter().copied())
                            {
                                justified[y as usize] = true;
                            }
                        }
                    }
                }
            }
        }
        // Subtract the new row from the substituted old row, including
        // both multiplicands separately and the combined additive side.
        for &(o, y, c) in new {
            *reduced.entry((o, y)).or_default() ^= c;
        }
        assert!(reduced.values().all(|&c| c == 0), "mismatch in row {x}");
    }
    assert!(omit.keys().all(|&y| justified[y as usize]));
    println!(
        "checked {} equations and {} eliminations",
        input.len(),
        omit.len()
    );
}
