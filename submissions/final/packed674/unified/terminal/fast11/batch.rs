//! 32-to-1 Frobenius reduction. The terminal stack uses forward
//! Frobenius in the claim, so the weights use its inverse.
use super::*;

pub const ROUNDS: usize = 5;
pub const QUERIES: usize = ROUNDS + 1;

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
fn replay(mut c: E, rounds: [(E, E); ROUNDS], scale: E) -> ([E; 32], E) {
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

pub fn reduce(tr: &mut Transcript, ts: [E; 32]) -> ([E; 32], E) {
    let mut folded = ts;
    let rounds = std::array::from_fn(|i| {
        let h = 16 >> i;
        let right = claim(&folded[h..2 * h]);
        tr.absorb_e(&[right.to_limbs()]);
        let lambda = E::from_limbs(tr.ground_t(1 << 63));
        for k in 0..h {
            folded[k] += phi(lambda, (128 - k) % 128) * folded[h + k];
        }
        (right, lambda)
    });
    let scale = E::from_limbs(tr.ground_t(1350901668993603));
    let (weights, target) = replay(claim(&ts), rounds, scale);
    assert_eq!(target, folded[0] * scale);
    assert_eq!(dot(&weights, &ts), target);
    (weights, target)
}
