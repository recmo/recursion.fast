use super::*;
// Transpose the four Frobenius twists onto the public weights.
fn sigma(mut x: E, k: usize) -> E {
    for _ in 0..32 * k {
        x = x.square()
    }
    x
}
fn tower() -> ([E; 4], [E; 4]) {
    let z = E::from(F64(2));
    let y = E::Y;
    let u = (z + sigma(z, 1)).inv();
    let v = (y + sigma(y, 2)).inv();
    (
        [E::ONE, z, y, z * y],
        [
            sigma(z, 1) * sigma(y, 2) * u * v,
            sigma(y, 2) * u * v,
            sigma(z, 1) * u * v,
            u * v,
        ],
    )
}
// Keep the last seven variables in address bits 8..14 so that the
// recursive verifier can use #674's factored DirectDot7 evaluators.
fn physical(i: usize) -> usize {
    ((i & 63) << 13) | (i >> 6)
}
// The B commit0_impl input is one embedded subfield value per K word.
pub fn pack_native(raw: &[u64]) -> Vec<E> {
    assert_eq!(raw.len(), 1 << 21);
    parallel::map_collect(1 << 19, |i| {
        let j = 4 * physical(i);
        let pair = |k: usize| (F64(raw[k]) + F64(2) * F64(raw[k + 1])).0;
        E::new(pair(j), pair(j + 2))
    })
}
// q32[2*j] and q32[2*j+1] occupy the low and high halves of word j.
// The upper 32 basis vectors equal z times the lower 32. Two expansions
// therefore give the two limbs of one extension coefficient directly.
fn pack_words(words: &[u64]) -> Vec<E> {
    use verifier::subdomain::expand;
    assert_eq!(words.len(), 1 << 20);
    parallel::map_collect(1 << 19, |i| {
        let i = physical(i);
        E::new(expand(words[2 * i]), expand(words[2 * i + 1]))
    })
}
fn pack(stack: &[E]) -> Vec<E> {
    let (basis, _) = tower();
    assert_eq!(stack.len(), 1 << 21);
    parallel::map_collect(1 << 19, |i| {
        let i = physical(i);
        let mut z = E::ZERO;
        for j in 0..4 {
            let a = stack[4 * i + j];
            assert_eq!(sigma(a, 1), a);
            z += basis[j] * a;
        }
        z
    })
}
pub fn weights(w: &[E]) -> Vec<[E; 4]> {
    let (_, dual) = tower();
    assert_eq!(w.len(), 1 << 21);
    parallel::map_collect(1 << 19, |i| {
        let i = physical(i);
        let mut r = [E::ZERO; 4];
        for j in 0..4 {
            let mut u = w[4 * i + j];
            for k in [0, 3, 2, 1] {
                r[k] += u * dual[j];
                if k != 1 {
                    u = sigma(u, 1);
                }
            }
        }
        r
    })
}
pub fn batch(w: &[[E; 4]], claim: E, answers: [E; 3], lambda: E) -> (Vec<E>, E) {
    let mut t = claim;
    for (j, a) in answers.iter().enumerate() {
        t += sigma(*a, j + 1);
    }
    let powers = [E::ONE, lambda, lambda.square(), lambda.square() * lambda];
    (
        parallel::map_collect(w.len(), |i| dot(&w[i], &powers)),
        t + dot(&answers, &powers[1..]),
    )
}
pub fn answers(w: &[[E; 4]], f: &[E]) -> [E; 3] {
    std::array::from_fn(|j| w.iter().zip(f).fold(E::ZERO, |a, (u, x)| a + u[j + 1] * *x))
}
pub fn fixture(mut seed: u64) -> (Vec<u64>, Vec<E>, E) {
    let mut word = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    // The pinned commit0_impl takes K words. Convert to tower coordinates
    // before comparing the generic four-limb and two-word packers.
    let captured = std::env::var_os("P674_STACK").map(|path| {
        let bytes = std::fs::read(path).expect("read #674 terminal K-stack");
        assert_eq!(bytes.len(), 8 << 21);
        bytes
            .chunks_exact(8)
            .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
            .collect::<Vec<_>>()
    });
    let f = if let Some(raw) = &captured {
        raw.iter().map(|&x| E::from(F64(x))).collect::<Vec<_>>()
    } else {
        (0..1 << 21)
            .map(|_| {
                let x = E::from(F64(word()));
                x + sigma(x, 1)
            })
            .collect::<Vec<_>>()
    };
    let w = if std::env::var_os("POINT_CLAIM").is_some() {
        // A multilinear point claim in physical address order, low bit first.
        let mut table = vec![E::ONE; 1 << 21];
        for i in 0..21 {
            let r = E::new(17 + i, 41 + 3 * i);
            for j in 0..1 << i {
                let v = table[j] * r;
                table[j + (1 << i)] = v;
                table[j] += v;
            }
        }
        table
    } else {
        (0..1 << 21).map(|_| E::new(word(), word())).collect()
    };
    let claim = dot(&f, &w);
    let words = f
        .chunks_exact(2)
        .map(|pair| {
            let [lo, hi] = [pair[0], pair[1]].map(|a| {
                let [x, y] = a.to_limbs();
                assert_eq!(y, 0);
                let coord = verifier::subdomain::contract(x);
                assert!(coord <= u32::MAX as u64);
                coord
            });
            lo | (hi << 32)
        })
        .collect::<Vec<_>>();
    let packed = pack_words(&words);
    assert_eq!(packed, pack(&f));
    let raw = captured.unwrap_or_else(|| f.iter().map(|x| x.to_limbs()[0]).collect());
    assert_eq!(packed, pack_native(&raw));
    (raw, w, claim)
}

// Evaluate the batch directly on the public weights. Frobenius and
// multiplication by a fixed scalar are both F2-linear. This table depends
// on lambda and must be rebuilt by the verifier for every proof.
pub fn verify_batch(w: &[E], target: E, a: [E; 3], lambda: E) -> (Vec<E>, E) {
    let (_, dual) = tower();
    let powers = [E::ONE, lambda, lambda.square(), lambda.square() * lambda];
    let mut lookup = vec![[E::ZERO; 256]; 16];
    for (j, tab) in lookup.iter_mut().enumerate() {
        for bit in 0..8 {
            let v = 1u128 << (j * 8 + bit);
            let mut u = E::new(v as u64, (v >> 64) as u64);
            let mut s = u;
            for k in [3, 2, 1] {
                u = sigma(u, 1);
                s += u * powers[k];
            }
            for i in 0..1 << bit {
                tab[i + (1 << bit)] = tab[i] + s;
            }
        }
    }
    let mix = |x: E| {
        let v = x.c0 as u128 | ((x.c1 as u128) << 64);
        lookup
            .iter()
            .zip(v.to_le_bytes())
            .fold(E::ZERO, |s, (t, b)| s + t[b as usize])
    };
    let mut claim = target;
    for i in 0..3 {
        claim += a[i] * powers[i + 1] + sigma(a[i], i + 1);
    }
    let combined = parallel::map_collect(1 << 19, |i| {
        let i = physical(i);
        let mut v = E::ZERO;
        for j in 0..4 {
            v += dual[j] * mix(w[4 * i + j]);
        }
        v
    });
    (combined, claim)
}
