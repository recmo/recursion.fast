// Local witness-placement experiment. No proof serialization or verifier dispatch.
pub fn check_private_acc(packet: &format::Signed, vk: Digest, statement: Digest) -> Vec<u8> {
    use stack::{PAGE, PUB_Y, WORDS};
    const START: usize = include_bytes!("keep.bin").len() / 4;
    const PUBLIC: usize = PUB_Y + 15;
    const LIMBS: usize = 90;
    let mut q = vec![0; WORDS];
    stack::write(&mut q, packet, vk, statement);
    let matrix = typed::Matrix::decode(include_bytes!("matrix.bin"));
    let witness = matrix.build(&mut q, &packet.pi).expect("typed witness");
    let (mut matrix, mut witness) = placement::project(matrix, witness, &mut q);
    let point_and_value = witness.public.split_off(15);
    assert_eq!(point_and_value.len(), LIMBS);
    let live = bridge::supported();
    let mut references = [0usize; LIMBS];
    for term in &mut matrix.terms {
        let y = term.y as usize;
        assert!(!(START..START + LIMBS).contains(&y));
        if (PUBLIC..PUBLIC + LIMBS).contains(&y) {
            references[y - PUBLIC] += 1;
            term.y = (START + y - PUBLIC) as u32;
        }
    }
    assert!(references.iter().all(|&n| n > 0));
    witness.z[PUBLIC..PUBLIC + LIMBS].fill(0);
    witness.z[START..START + LIMBS].copy_from_slice(&point_and_value);
    stack::place(&mut q, &witness.z[..WORDS]);
    let mut bytes = Vec::new();
    for i in 0..LIMBS {
        let addr = stack::moved(START + i).unwrap();
        assert_eq!(addr, 24 * PAGE + START + i);
        assert!(live[addr / 2]);
        let word = stack::view(&q, &witness.public, START + i);
        assert_eq!(word, point_and_value[i]);
        bytes.extend(word.to_le_bytes());
        assert_eq!(stack::view(&q, &witness.public, PUBLIC + i), 0);
    }
    assert!(matrix.violations(&witness.z).is_empty());
    // Each changed limb must break at least one incident row.
    for i in 0..LIMBS {
        witness.z[START + i] ^= 1;
        assert!(!matrix.violations(&witness.z).is_empty(), "unbound limb {i}");
        witness.z[START + i] ^= 1;
    }
    println!("retained={START} occupied={} free={} moved={} terms={}",
        START + LIMBS, 61 * 4096 - START - LIMBS, references.iter().sum::<usize>(), matrix.terms.len());
    bytes
}
