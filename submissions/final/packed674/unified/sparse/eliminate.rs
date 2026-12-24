// Offline only. Solve the original system, then independently check the
// smaller system and invert the witness mapping before proving anything.
use super::{
    stack,
    typed::{Matrix, Witness},
};
use std::{fs, path::Path};

pub fn transform(dir: &Path, q: &mut [u64], mut w: Witness) -> (Matrix, Witness) {
    let get = |name| fs::read(dir.join(name)).unwrap();
    let word = |p: &[u8]| u32::from_le_bytes(p[..4].try_into().unwrap()) as usize;
    let keep = get("keep.bin");
    let recover = get("recover.bin");
    let mut restored = w.z.clone();
    for page in (0..17).chain(48..53) {
        let start = page * stack::PAGE;
        restored[start..start + stack::PAGE].fill(0);
    }
    let old = std::mem::replace(&mut w.z, restored.clone());
    for (i, p) in keep.chunks_exact(4).enumerate() {
        let y = word(p);
        if y == u32::MAX as usize {
            continue;
        }
        w.z[i] = old[y];
        restored[y] = w.z[i];
    }
    for p in recover.chunks_exact(12) {
        let at = |i| {
            if i == u32::MAX as usize {
                0
            } else {
                restored[i]
            }
        };
        restored[word(p)] = at(word(&p[4..])) ^ at(word(&p[8..]));
    }
    assert_eq!(restored, old, "reconstructed logical witness");
    stack::place(q, &w.z[..stack::WORDS]);
    for y in 0..=stack::ONE_Y {
        assert_eq!(w.z[y], stack::view(q, &w.public, y), "remapped cell {y}");
    }
    let reduced = Matrix::decode(&get("matrix.raw"));
    assert!(reduced.violations(&w.z).is_empty());
    eprintln!(
        "checked original and reduced constraints, restored {} omitted cells",
        recover.len() / 12
    );
    (reduced, w)
}
