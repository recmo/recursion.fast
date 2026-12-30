const BITS: usize = {
    let (mut i, mut n) = (0,0);
    while i<NONCES.len() { n+=NONCES[i].1; i+=1; }
    n
};
const BYTES: usize = BITS.div_ceil(8);
pub const SAVE: usize = NONCES.len()*8-BYTES;
pub fn encode(logical: &[u8]) -> Option<Vec<u8>> {
    if logical.len()<FIXED {return None;}
    let mut out=vec![0;BYTES];
    let (mut bit,mut last)=(0,0);
    for (p,n) in NONCES {
        write_nonce(&mut out[..BYTES],&mut bit,u64::from_le_bytes(logical[p..p+8].try_into().ok()?),n)?;
        out.extend(&logical[last..p]);
        last=p+8;
    }
    out.extend(&logical[last..]);
    Some(out)
}
pub fn decode(pi: &[u8]) -> Option<Vec<u8>> {
    if pi.len()<FIXED-SAVE || (BITS%8!=0 && pi[BYTES-1]>>(BITS%8)!=0) {return None;}
    let (table,mut rest)=pi.split_at(BYTES);
    let mut out=Vec::with_capacity(pi.len()+SAVE);
    let mut bit=0;
    for (p,n) in NONCES {
        let (prefix,tail)=rest.split_at_checked(p-out.len())?;
        out.extend(prefix);
        rest=tail;
        let mut v=0u64;
        for i in 0..n {
            v|=(((table[bit/8]>>(bit%8))&1) as u64)<<i;
            bit+=1;
        }
        out.extend(v.to_le_bytes());
    }
    out.extend(rest);
    Some(out)
}
