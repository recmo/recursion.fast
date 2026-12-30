// Read the three shared sumchecks without a witness or prover state.
pub(super) fn read(rd:&mut super::Reader<'_>, matrix:&typed::Matrix, public:&[u64])
    -> Option<([Endpoint;2],typed_sum::Claim,acc::Opening,F)> {
    let mut r=vec![rd.group(1<<58)?];
    r.extend((0..26).map(|_|rd.draw()));
    let mut tau=r[..15].to_vec();
    for _ in 0..5 { tau.push(rd.group(1<<63)?); }
    let alpha=rd.group(1<<63)?;
    if alpha==Z {return None;}
    let mut mix_acc=rd.group(1<<63)?;
    let mut transcript=acc::Opening{end:Z,groups:[Z;6],r:vec![],weights:[r[..15].to_vec(),vec![]]};
    let mut claim=Claim::first(&r);
    let mut top=None;
    let (mut rx,mut ry)=(vec![],vec![]);
    let mut abc=[Z;3];
    let (mut gamma,mut eta,mut full)=(Z,Z,Z);
    for stage in 0..3 {
        let mut value=claim.value+claim.iota(stage+1);
        if stage==1 {
            gamma=rd.group(1<<62)?;
            eta=rd.group(1<<63)?;
            let s=claim.point.iter().fold(O,|acc,&a|acc*a*(O+a));
            if s==Z || eta==Z {return None;}
            mix_acc=rd.group(1<<63)?;
            transcript.weights[1]=claim.point.clone();
            value+=mix_acc*acc::scale(&claim.point)*transcript.end;
            value+=eta*s*(abc[0]+gamma*(abc[1]+gamma*abc[2]));
        }
        let mut point=vec![];
        let width=[23,21,0][stage];
        for j in 0..24 {
            let mode=claim.point.get(j).copied();
            let degree=2+usize::from(stage==0)+usize::from(j>=15);
            let mut p=[Z;5];
            let omit=usize::from(mode.is_none());
            for k in 0..=degree { if k!=omit {p[k]=rd.word()?;} }
            p[omit]=value+mode.unwrap_or(O)*p[1..].iter().copied().sum::<F>();
            let u=rd.group(if degree==4 {1<<61} else {1<<62})?;
            value=at(&p,u);
            point.push(u);
            if j<width {transcript.r.push(u);}
            if stage==0 && j==19 {
                rx=point.clone();
                for a in &mut abc {*a=rd.word()?;}
                let prefix=(15..20).fold(O,|v,i|v*(O+tau[i]+rx[i]));
                value+=alpha*prefix*(abc[0]*abc[1]+abc[2]);
            }
            if stage==1 && j==20 {
                ry=point.clone();
                let (d,q)=shift(&claim.point,&ry).ok()?;
                let y=eq(&q);
                let g=[O,gamma,gamma.square(),gamma.square()];
                let mut m=Z;
                for (i,x) in eq(&rx).into_iter().enumerate() {
                    for t in matrix.row(i) {
                        m+=x*g[t.o as usize]*t.c*y[t.y as usize];
                    }
                }
                full=rd.word()?;
                value+=eta*d*m*full;
            }
            if j+1==width {
                transcript.end=rd.word()?;
                value+=mix_acc*transcript.end;
                if stage==1 {for g in &mut transcript.groups {*g=rd.word()?;}}
            }
        }
        let mut f=[Z;5];
        for v in &mut f[1..] {*v=rd.word()?;}
        let mut b=[Z;5];
        if stage==0 {for v in &mut b {*v=rd.word()?;}}
        claim.restore(&point,value,&mut f,(stage==0).then_some(b))?;
        let beta=rd.group(1<<61)?;
        claim=Claim::next(&point,beta,at(&f,beta));
        if stage==0 {top=Some(claim.endpoint(at(&b,beta)+claim.output_iota(),true));}
    }
    let bits=rd.word()?;
    let rho=rd.group(1<<60)?;
    let private=(full+bits+super::sponge::typed_public(public,&ry)
        +super::sponge::typed_padding(&ry))*F::new(3,0).inv();
    Some(([claim.endpoint(claim.value,false),top?],
          typed_sum::Claim{ry,scale:O,private,plane:bits},transcript,rho))
}
