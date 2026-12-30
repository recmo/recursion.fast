// The sponge-only trial uses the same bounded nonce widths on both sides.
// A slot gives the number of E elements followed by a nonce of w bits.
fn slots(extra:bool)->Vec<(usize,usize)> {
    let mut s=vec![(0,11)];
    for j in 0..if extra {4} else {3} {
        for i in 0..15 {s.push((2+usize::from(j==0)+usize::from(i==0 && j==3),7));}
        for _ in 0..9 {s.push((3+usize::from(j==0),if j==0 {8} else {7}));}
        s.push((if j==0 {9} else {4},8));
    }
    s.push((0,7));
    s.extend([(1,7);5]);
    s.push((0,20));
    s
}
fn pack_front(logical:&[u8],extra:bool)->Option<Vec<u8>> {
    let s=slots(extra);
    let mut out=vec![0;s.iter().map(|x|x.1).sum::<usize>().div_ceil(8)];
    let (mut bit,mut offset)=(0,0);
    for (n,width) in s {
        let end=offset+16*n;
        out.extend(logical.get(offset..end)?);
        let nonce=u64::from_le_bytes(logical.get(end..end+8)?.try_into().ok()?);
        wire::write_nonce(&mut out,&mut bit,nonce,width)?;
        offset=end+8;
    }
    (offset==logical.len()).then_some(out)
}
fn unpack_front(data:&[u8],extra:bool)->Option<Vec<u8>> {
    let s=slots(extra);
    let bits=s.iter().map(|x|x.1).sum::<usize>();
    let (nonces,mut rest)=data.split_at_checked(bits.div_ceil(8))?;
    if bits%8!=0 && nonces.last()?>>(bits%8)!=0 {return None;}
    let mut bit=0;
    let mut out=Vec::new();
    for (n,width) in s {
        let (fields,tail)=rest.split_at_checked(16*n)?;
        out.extend(fields);
        rest=tail;
        let mut v=0u64;
        for i in 0..width {
            v|=(((nonces[bit/8]>>(bit%8))&1) as u64)<<i;
            bit+=1;
        }
        out.extend(v.to_le_bytes());
    }
    rest.is_empty().then_some(out)
}
