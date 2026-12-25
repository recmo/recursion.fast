//! 32-to-1 Frobenius reduction. The terminal stack uses forward
//! Frobenius in the claim, so the weights use its inverse.
use super::*;

pub const TAIL: &[(usize, usize)] = &[
    (0, 2),
    (3, 7),
    (0, 2),
    (3, 7),
    (0, 2),
    (3, 7),
    (0, 2),
    (3, 7),
    (0, 2),
    (3, 7),
    (3, 20),
];
pub const QUERIES: usize = 6;

fn phi(mut x: E, k: usize) -> E {
    if k >= 64 {
        x = x.frobenius();
    }
    (0..k % 64).fold(x, |v, _| v.square())
}

fn claim(ts: &[E]) -> E {
    ts.iter().enumerate().map(|(k, &t)| phi(t, k)).sum()
}

// The reader needs only the public claim, right halves and challenges.
fn replay(mut c: E, rounds: [(E, E); 5], scale: E) -> ([E; 32], E) {
    let mut weights = [scale; 32];
    for (i, (right, lambda)) in rounds.into_iter().enumerate() {
        let h = 16 >> i;
        c += phi(right, h) + lambda * right;
        for (j, w) in weights.iter_mut().enumerate() {
            if j & h != 0 {
                *w *= phi(lambda, (128 - j % h) % 128);
            }
        }
    }
    (weights, scale * c)
}

fn fold(mut ts: [E; 32], mut draw: impl FnMut(E) -> E) -> ([(E, E); 5], E) {
    let rounds = std::array::from_fn(|i| {
        let h = 16 >> i;
        let right = claim(&ts[h..2 * h]);
        let lambda = draw(right);
        for k in 0..h {
            ts[k] += phi(lambda, (128 - k) % 128) * ts[h + k];
        }
        (right, lambda)
    });
    (rounds, ts[0])
}

pub fn reduce(tr: &mut Transcript, ts: [E; 32]) -> ([E; 32], E) {
    let (rounds, value) = fold(ts, |right| {
        tr.absorb_e(&[right.to_limbs()]);
        E::from_limbs(tr.ground_t(1 << 63))
    });
    let scale = E::from_limbs(tr.ground_t(1350901668993603));
    let (weights, target) = replay(claim(&ts), rounds, scale);
    assert_eq!(target, value * scale);
    assert_eq!(dot(&weights, &ts), target);
    (weights, target)
}

#[test]
fn replay_matches_direct_contraction() {
    for j in 0..32 {
        let mut ts = [E::ZERO; 32];
        ts[j] = E::new(100 + j as u64, 37);
        let mut n = 0;
        let (mut rounds, v) = fold(ts, |_| {
            n += 1;
            E::new(n, n * 79)
        });
        let (w, c) = replay(claim(&ts), rounds, E::ONE);
        assert_eq!(c, v);
        assert_eq!(dot(&w, &ts), c);
        rounds[4].0 += E::ONE;
        assert_ne!(replay(claim(&ts), rounds, E::ONE).1, c);
    }
}
