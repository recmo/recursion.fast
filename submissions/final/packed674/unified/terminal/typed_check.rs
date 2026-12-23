#![allow(dead_code)]
mod format;
mod keccak;
mod rows;
mod stack;
mod typed;
use std::fs::read;
use std::path::Path;

fn main() {
    let args: Vec<_> = std::env::args_os().collect();
    let bytes = read(&args[1]).unwrap();
    if let Some(raw) = args.get(3) {
        assert!(typed::unpack(&bytes) == read(raw).unwrap());
        println!("compact matrix matches the Lean export byte for byte");
    }
    let m = typed::Matrix::decode(&bytes);
    let path = Path::new(&args[2]);
    let neg = path.is_dir();
    let packet = if neg {
        // This negative control has a valid signature but its key disagrees
        // with that absorbed into the intermediate proof's recorded trace.
        let mut pi = read(path.join("joint.bin")).unwrap();
        let data = read(path.join("joint.trace")).unwrap();
        let mut b = data.as_slice();
        let mut tr = vec![];
        while !b.is_empty() {
            let n = u64::from_le_bytes(b[..8].try_into().unwrap()) as usize;
            tr.push((b[8..8 + n].to_vec(), b[8 + n..40 + n].try_into().unwrap()));
            b = &b[40 + n..];
        }
        let (vk, sig) = format::toy_sign(21, &format::trace_digest(&tr));
        assert_ne!(&pi[72..104], &vk);
        pi[72..104].copy_from_slice(&vk);
        format::Signed { pi, tr, sig }
    } else {
        format::from_file(&read(path).unwrap()).unwrap()
    };
    let vk = packet.pi[72..104].try_into().unwrap();
    let f = keccak::node_stmt(
        packet.pi[8..40].try_into().unwrap(),
        packet.pi[40..72].try_into().unwrap(),
    );
    assert!(format::sig_ok(
        &vk,
        &format::trace_digest(&packet.tr),
        &packet.sig
    ));
    let mut q = vec![0; stack::WORDS];
    stack::write(&mut q, &packet, vk, f);
    match m.build(&mut q, &packet.pi) {
        Ok(mut w) => {
            assert!(!neg, "accepted a mismatched key");
            println!(
                "all {} entries verified, outgoing header {} words",
                m.terms.len(),
                w.public.len()
            );
            for y in [
                stack::PUB_Y + 7,
                stack::PUB_Y + 11,
                stack::MD_Y,
                stack::SIG_Y,
            ] {
                w.z[y] ^= 1;
                assert!(!m.violations(&w.z).is_empty());
                w.z[y] ^= 1;
            }
        }
        Err(rows) => {
            eprintln!("{} failed constraints", rows.len());
            for &x in rows.iter().take(12) {
                eprintln!(
                    "{x}: {:?}",
                    m.row(x)
                        .iter()
                        .map(|t| (t.o, t.y))
                        .take(15)
                        .collect::<Vec<_>>()
                );
            }
            assert!(neg);
            assert_eq!(rows, [79552, 79560, 79568, 79576]);
        }
    }
}
