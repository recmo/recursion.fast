pub(super) fn unpack(wire:&[u8])->Option<Vec<u8>> {
    if !(END..=CAP).contains(&wire.len()) {return None;}
    let mut pi=wire.to_vec();
    let (drop,tail,high)=match pi[MARK]>>6 {
        0=>return Some(pi),
        1=>(3,32,16),
        2=>(2,22,0),
        _=>(2,22,16),
    };
    if pi.len()<MIN { return None; }
    let boundary=MARK-tail;
    pi.extend_from_slice(&wire[HIGH..HIGH+high]);
    pi.extend_from_slice(&wire[boundary+1..MARK]);
    pi.push((wire[boundary]&0xc0)|(wire[MARK]&0x3f));
    pi[HIGH..HIGH+high].fill(0);
    pi[1..7].fill(0);
    pi[END-80..END].fill(0);
    let (mut src,mut dst)=(0,0);
    for (i,(_,width)) in front::slots().into_iter().filter(|&(_,w)|w!=0).enumerate() {
        let keep=if (8..93).contains(&i) {width-drop} else {width};
        for j in 0..keep {
            let bit=(wire[byte(src)]>>(src%8))&1;
            pi[byte(dst+j)]|=bit<<((dst+j)%8);
            src+=1;
        }
        dst+=width;
    }
    let mut canonical=pi.clone();
    pack(&mut canonical);
    (canonical==wire).then_some(pi)
}
