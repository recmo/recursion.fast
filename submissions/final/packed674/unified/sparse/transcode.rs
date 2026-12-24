//! Repack an already generated 17/12/10 sparse logical proof.
mod holes;
fn main() {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).expect("fixture directory"));
    let logical = std::fs::read(dir.join("terminal.bin")).unwrap();
    let transport =
        holes::encode(&logical).expect("non-sparse row, short paths, or nonce overflow");
    let restored = holes::decode(&transport).unwrap();
    assert_eq!(logical, restored);
    println!(
        "Logical {} bytes, in-place transport {} bytes",
        logical.len(),
        transport.len()
    );
    std::fs::write(dir.join("inplace.bin"), transport).unwrap();
}
