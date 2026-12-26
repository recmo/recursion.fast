use keccak256::{Hasher, OUT_LEN, hash_position_rows};

#[test]
fn position_rows_match_individual_queries() {
    let key = [47; 32];
    for (len, width) in [
        (64, Some(29)),
        (64, Some(30)),
        (64, Some(31)),
        (176, None),
        (192, None),
        (224, None),
        (256, None),
    ] {
        let stride = if width.is_some() { 64 } else { 256 };
        let data: Vec<_> = (0..stride * 19).map(|i| (i * 13 + i / 263) as u8).collect();
        let mut out = [[0; OUT_LEN]; 19];
        hash_position_rows(&key, &data, stride, 0, len, 0xe3, 65530, width, 0, &mut out);
        for (i, digest) in out.iter().enumerate() {
            let mut row = data[i * stride..][..len].to_vec();
            if let Some(w) = width {
                for start in [24, 56] {
                    row[start..start + 32 - w].fill(0);
                }
            }
            let mut h = Hasher::new();
            h.update(&key)
                .update(&row)
                .update(&[0xe3])
                .update(&(65530 + i as u32).to_le_bytes());
            assert_eq!(*digest, h.finalize());
        }
    }
}
