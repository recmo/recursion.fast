include!("bridge_shared.rs");
// Keep the last seven variables in address bits 8..14 so that the
// recursive verifier can use #674's factored DirectDot7 evaluators.
fn physical(i: usize) -> usize {
    ((i & 63) << 13) | (i >> 6)
}
