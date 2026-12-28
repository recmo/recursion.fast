//! The verifier samples one point at a time. The prover batches the same queries.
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
        let first = (start / 4 + i * GROUPS) as u64;
        if o.wide_conns().is_some() {
            // Secure CRT workers fill separate tiles concurrently. The
            // service pool may already be processing the preceding leaves.
            o.ask_nonces_here(&p, first, ds);
        } else {
            oracle::batch_nonces(o, &p, first, ds);
        }
        for (row, d) in chunk.chunks_exact_mut(4).zip(ds) {
            for (j, x) in row.iter_mut().enumerate() {
                *x = lane(d, j);
            }
        }
    }
    Some(())
}

#[test]
fn batch_matches_single_points() {
    let o = oracle::Local::keyed(&[0x95; 32]);
    for (i, l) in LEVELS.iter().enumerate() {
        let end = 1 << l.height;
        assert!(query(i, end).is_none());
        let mut xs = [F64::ZERO; 12];
        fill(&o, i, end - xs.len(), &mut xs).unwrap();
        for (j, x) in xs.iter().enumerate() {
            assert_eq!(*x, point(&o, i, end - xs.len() + j).unwrap().0);
        }
    }
}
