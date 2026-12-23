//! Pure4 to unary handoff. The accumulator proof is an input to the
//! compression circuit, never the outer proof. No leaf, signature or key
//! is needed here. Use the same word order as Packed674.Unary.encode.
pub const PROOF_BYTES: usize = 95_800;
pub const ANSWERS: usize = 886;
pub const WORDS: usize = (PROOF_BYTES + 32 * ANSWERS) / 8;

pub fn encode<'a>(
    proof: &[u8],
    answers: impl ExactSizeIterator<Item = &'a [u8; 32]>,
) -> Option<Vec<u64>> {
    if proof.len() != PROOF_BYTES
        || &proof[..8] != b"Slvm4\0\0\x02"
        || proof[8..16] != 2u64.to_le_bytes()
        || answers.len() != ANSWERS
    {
        return None;
    }
    let mut words = Vec::with_capacity(WORDS);
    let mut append = |b: &[u8]| {
        words.extend(
            b.chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap())),
        );
    };
    append(proof);
    for a in answers {
        append(a);
    }
    Some(words)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_shape_and_endianness() {
        let mut pi = vec![0; PROOF_BYTES];
        pi[..8].copy_from_slice(b"Slvm4\0\0\x02");
        pi[8..16].copy_from_slice(&2u64.to_le_bytes());
        let mut answers = vec![[0u8; 32]; ANSWERS];
        answers[0][1] = 9;
        answers[ANSWERS - 1][31] = 7;
        let words = encode(&pi, answers.iter()).unwrap();
        assert_eq!(words.len(), 15519);
        assert_eq!(words[PROOF_BYTES / 8], 9 << 8);
        assert_eq!(words[WORDS - 1], 7 << 56);
        assert!(encode(&pi[1..], answers.iter()).is_none());
        assert!(encode(&pi, answers[1..].iter()).is_none());
        pi[8] = 1;
        assert!(encode(&pi, answers.iter()).is_none());
        pi[8] = 2;
        pi[7] = 3;
        assert!(encode(&pi, answers.iter()).is_none());
    }
}
