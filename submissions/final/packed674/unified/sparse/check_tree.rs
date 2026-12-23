pub fn check_sparse(o: &dyn Oracle, f: &[E]) {
    let k = f.len() / 16;
    let cols: Vec<Vec<_>> = (0..32)
        .map(|j| {
            f.chunks_exact(16)
                .map(|r| F64(r[j / 2].to_limbs()[j % 2]))
                .collect()
        })
        .collect();
    let prep = b::crt::Prepared::new(&cols);
    let mut pts = vec![F64::ZERO; k];
    domain::fill(o, 0, 0, &mut pts).unwrap();
    let mut rows = vec![F64::ZERO; k * 32];
    prep.block(&pts, &mut rows);
    for (p, r) in rows.chunks_exact(32).enumerate() {
        let mut original = Vec::new();
        row_bytes(r, &mut original);
        let short = layout::compact(&original).unwrap();
        let mut restored = layout::restore(short).unwrap().to_vec();
        assert_eq!(restored, original);
        header(&mut original, 0, leaf(0, p));
        header(&mut restored, 0, leaf(0, p));
        assert_eq!(original.len(), 261);
        assert_eq!(o.ask(&restored), o.ask(&original));
    }
    let fixture = std::path::PathBuf::from(std::env::args_os().nth(3).unwrap());
    super::compact_wire::check(
        &std::fs::read(fixture.join("terminal.bin")).unwrap(),
        &std::fs::read(fixture.join("terminal.trace")).unwrap(),
        &rows,
    );
    let mut invalid = [0; 256];
    invalid[192] = 1;
    assert!(layout::compact(&invalid).is_none());
    assert!(layout::restore(&invalid[..191]).is_none());
    println!("{k} CRT rows and leaf queries checked, saving 64 bytes per first-layer sample");
}
