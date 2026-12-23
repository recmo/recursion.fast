#![allow(dead_code)]
mod format;
mod keccak;
mod rows;

fn main() {
    let a: Vec<_> = std::env::args().collect();
    let data = std::fs::read(&a[1]).unwrap();
    let s = format::from_file(&data).unwrap();
    let header = std::fs::read(&a[2]).unwrap();
    assert_eq!(header.len(), 104);
    let lanes = rows::messages(&s, header[0..32].try_into().unwrap(),
        header[32..64].try_into().unwrap(), header[64..96].try_into().unwrap(),
        u64::from_le_bytes(header[96..104].try_into().unwrap()));
    std::fs::write(&a[3], lanes).unwrap();
}
