// One little-endian bit stream per layer. Bits 0..192 come first, then
// the high bits of word 3, in increasing order. Unused high bits are zero.
type Label = [u8; 32];

pub fn trim(label: &mut Label, bits: usize) {
    assert!((229..=256).contains(&bits));
    let word = u64::from_le_bytes(label[24..].try_into().unwrap());
    label[24..].copy_from_slice(&(word & (u64::MAX << (256 - bits))).to_le_bytes());
}

#[derive(Default)]
pub struct Writer {
    data: Vec<u8>,
    end: usize,
}

impl Writer {
    pub fn push(&mut self, label: &Label, bits: usize) {
        assert!((229..=256).contains(&bits));
        self.data.resize((self.end + bits).div_ceil(8), 0);
        for j in (0..192).chain(448 - bits..256) {
            self.data[self.end / 8] |= ((label[j / 8] >> (j % 8)) & 1) << (self.end % 8);
            self.end += 1;
        }
    }

    pub fn finish(self) -> Vec<u8> {
        self.data
    }
}

#[derive(Default)]
pub struct Reader(usize);

impl Reader {
    pub fn read(&mut self, data: &[u8], bits: usize) -> Option<Label> {
        if !(229..=256).contains(&bits) || self.0.checked_add(bits)?.div_ceil(8) > data.len() {
            return None;
        }
        let mut label = [0; 32];
        for j in (0..192).chain(448 - bits..256) {
            label[j / 8] |= ((data[self.0 / 8] >> (self.0 % 8)) & 1) << (j % 8);
            self.0 += 1;
        }
        Some(label)
    }

    pub fn finish(self, data: &mut &[u8]) -> Option<()> {
        let (used, rest) = data.split_at_checked(self.0.div_ceil(8))?;
        if self.0 % 8 != 0 && used.last()? >> (self.0 % 8) != 0 {
            return None;
        }
        *data = rest;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundaries() {
        for first in 229..=256 {
            for second in 229..=256 {
                let mut writer = Writer::default();
                let mut a = std::array::from_fn(|i| (i * 73 + first) as u8);
                let mut b = std::array::from_fn(|i| (i * 17 + second) as u8);
                writer.push(&a, first);
                writer.push(&b, second);
                let mut bytes = writer.finish();
                let n = (first + second).div_ceil(8);
                assert_eq!(bytes.len(), n);
                trim(&mut a, first);
                trim(&mut b, second);
                let mut r = Reader::default();
                assert_eq!(r.read(&bytes, first), Some(a));
                assert_eq!(r.read(&bytes[..n - 1], second), None);
                assert_eq!(r.read(&bytes, second), Some(b));
                if (first + second) % 8 != 0 {
                    bytes[n-1] |= 128;
                    assert!(Reader(first+second).finish(&mut bytes.as_slice()).is_none());
                    bytes[n-1] &= 127;
                }
                bytes.push(173);
                let mut stream = bytes.as_slice();
                r.finish(&mut stream).unwrap();
                assert_eq!(stream, [173]);
            }
        }
    }
}
