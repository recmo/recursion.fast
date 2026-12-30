// Recompute the sumcheck endpoint from the messages alone.
use super::Reader;
pub fn read(rd:&mut Reader<'_>)->Option<[Claim;3]> {
    let mut r=vec![rd.group(1<<58)?];
    r.extend((0..26).map(|_|rd.draw()));
    let mut wb=outer(&eq_table(&r[15..24]),&eq_table(&r[24..]));
    let mut c=Claim{point:r[..15].to_vec(),weights:linear_transpose(&flat(&wb)),value:E::ZERO};
    let mut top=None;
    let mut direct=None;
    for step in 1..=4 {
        let first=step==1;
        if step==4 {
            let short=rd.word()?;
            c.value+=short;
            direct=Some(Claim{value:short,point:c.point.clone(),weights:c.weights.clone()});
        }
        let mut claim=c.value+iota(step,&c.point,&c.weights);
        let mut point=Vec::new();
        let mut wf: Vec<Row>=(0..U).map(|u| from_fn(|x|c.weights[index(u,x)])).collect();
        wf.resize(512,ZERO);
        for j in 0..24 {
            let local=j>=15;
            let deg=2+usize::from(first)+usize::from(local);
            let mut poly=ZERO;
            let omit=usize::from(local);
            for k in 0..=deg {if k!=omit {poly[k]=rd.word()?;}}
            let sum=poly[1..].iter().copied().sum::<E>();
            poly[omit]=if local {claim+sum} else {claim+c.point[j]*sum};
            let t=rd.group(if local && first {1<<61} else {1<<62})?;
            claim=eval(&poly,t);
            point.push(t);
            if local {
                fold(&mut wf,1,t);
                if first {fold(&mut wb,1,t);}
            }
        }
        let mut a=ZERO;
        for v in &mut a[1..] {*v=rd.word()?;}
        let mut b=ZERO;
        if first {for v in &mut b {*v=rd.word()?;}}
        let check=|row| {
            let mut h=ZERO;
            add::<false,false>(&mut h,row,row,wf[0],ZERO);
            if first {add::<true,false>(&mut h,b,b,wb[0],ZERO);}
            h[0]
        };
        let constant=check(a);
        a[0]=E::ONE;
        let coefficient=check(a)+constant;
        if coefficient==E::ZERO {return None;}
        a[0]=(claim+constant)*coefficient.inv();
        if check(a)!=claim {return None;}
        let beta=rd.group(1<<61)?;
        let mut powers=[E::ONE;5];
        for i in 1..5 {powers[i]=powers[i-1]*beta;}
        let weights=flat(&outer(&eq_table(&point[15..]),&powers));
        point.truncate(15);
        c=Claim{point:point.clone(),weights:linear_transpose(&weights),value:eval(&a,beta)};
        if first {
            top=Some(Claim{value:eval(&b,beta)+iota(0,&point,&weights),point,weights});
        }
    }
    Some([c,top?,direct?])
}
