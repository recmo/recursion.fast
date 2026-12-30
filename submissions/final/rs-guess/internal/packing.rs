// Wire format from odinfree #1327. Offsets exclude the omitted 96-byte header.
use super::front;

const END: usize = front::SIZE - 96;
const MARK: usize = END - 1;
const HIGH: usize = 4824;
const MIN: usize = 19638;
const CAP: usize = 1 << 20;

fn byte(bit: usize) -> usize {
    if bit < 48 { 1 + bit / 8 } else { END - 80 + (bit - 48) / 8 }
}

// Construct the shorter nonce stream separately so failure leaves the input intact.
fn narrow(pi: &[u8], widths: &[(usize, usize)], drop: usize) -> Option<[u8; 64]> {
    let mut out = [0; 64];
    let (mut src, mut dst, mut i) = (0, 0, 0);
    for &(_, width) in widths {
        if width == 0 { continue; }
        let keep = if (8..93).contains(&i) { width - drop } else { width };
        for j in 0..width {
            let bit = (pi[byte(src)] >> (src % 8)) & 1;
            if j < keep {
                out[dst / 8] |= bit << (dst % 8);
                dst += 1;
            } else if bit != 0 {
                return None;
            }
            src += 1;
        }
        i += 1;
    }
    assert_eq!((src, dst, i), (680, 680 - 85 * drop, 94));
    Some(out)
}

pub(super) fn pack(pi: &mut Vec<u8>) {
    if !(MIN..=CAP).contains(&pi.len()) || pi[0] != 0x53 || pi[7] != 3 || pi[MARK] != 0 {
        return;
    }
    let zero = pi[HIGH..HIGH + 16] == [0; 16];
    let widths = front::slots();
    // tag, nonce bits removed per ordinary field, path bytes in front, high slot
    for (tag, drop, tail, high) in [(0x40,3,32,16), (0xc0,2,22,16), (0x80,2,22,0)] {
        let end = pi.len() - tail - high;
        if end < MIN || (high != 0 && !zero) { continue; }
        let Some(stream) = narrow(pi, &widths, drop) else { continue };
        let boundary = MARK - tail;
        pi[1..7].copy_from_slice(&stream[..6]);
        pi[END-80..=boundary].copy_from_slice(&stream[6..86-tail]);
        let last = pi[pi.len()-1];
        pi[boundary] |= last & 0xc0;
        pi[MARK] = tag | (last & 0x3f);
        pi.copy_within(end+high..end+high+tail-1, boundary+1);
        pi.copy_within(end..end+high, HIGH);
        pi.truncate(end);
        return;
    }
}
