include!("bridge_shared.rs");

// Each 4096-word page contains 2048 four-limb coefficients. Pull the
// physical permutation back into both the message and the dual weights.
fn physical(i: usize) -> usize {
    static INVERSE: std::sync::OnceLock<[usize; layout::COUNT]> = std::sync::OnceLock::new();
    let pages = INVERSE.get_or_init(|| layout::inverse(&placement::pages()));
    let j = ((i & 63) << 13) | (i >> 6);
    let stride = layout::PAGE / 2;
    pages[j / stride] * stride + j % stride
}
