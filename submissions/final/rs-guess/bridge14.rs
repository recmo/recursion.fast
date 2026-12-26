include!("bridge_shared.rs");
const BLOCKS: [(usize, usize, usize); 18] = include!("blocks.rs");
// The tile outside the supported pages is a sentinel, never a source of weights.
fn tile_index(i: usize) -> usize {
    static SOURCE: std::sync::OnceLock<[usize; 2048]> = std::sync::OnceLock::new();
    let source = SOURCE.get_or_init(|| {
        let mut source = [752; 2048];
        for (bits, src, dst) in BLOCKS {
            for j in 0..1 << bits {
                let slot = &mut source[(dst << bits) + j];
                assert_eq!(*slot, 752);
                *slot = (src << bits) + j;
                assert_ne!(*slot, 752);
            }
        }
        source
    });
    let lane = i % 16;
    let band = i / 4096;
    let tile = lane % 2 + band % 32 * 2 + lane / 2 % 4 * 64 + band / 32 * 256 + lane / 8 * 1024;
    256 * source[tile] + i / 16 % 256
}

fn padding(i: usize) -> bool {
    LOW[0] == 24832 && (i % 16 >= 14 || (i % 16 >= 8 && i / 16 >= 24576))
}

fn physical(i: usize) -> usize {
    if LOW[0] == 24832 {
        return tile_index(i);
    }
    static INVERSE: std::sync::OnceLock<[usize; 256]> = std::sync::OnceLock::new();
    let pages = INVERSE.get_or_init(|| layout::inverse(&placement::pages()));
    let j = ((i & 63) << 13) | (i >> 6);
    pages[j / 2048] * 2048 + j % 2048
}

pub fn supported() -> Vec<bool> {
    let mut live = vec![false; 1 << 19];
    for i in 0..16 * 24832 {
        let j = tile_index(i);
        let pad = i % 16 >= 14 || (i % 16 >= 8 && i / 16 >= 24576);
        assert_eq!(j / 256 == 752, pad);
        if !pad {
            assert!(!std::mem::replace(&mut live[j], true));
        }
    }
    assert_eq!(live.iter().filter(|&&b| b).count(), 346112);
    for (i, &used) in live.iter().enumerate() {
        assert_eq!(used, matches!(layout::packed(i/2048), 0..157 | 180..192));
    }
    live
}
