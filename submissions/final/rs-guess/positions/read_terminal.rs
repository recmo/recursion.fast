// Standalone signed-trace replay. Only public matrix cache files are read.
struct Log<'a>(&'a fs6::Trace,std::sync::Mutex<usize>);
impl Oracle for Log<'_> {
    fn name(&self)->&'static str {"signed trace"}
    fn ask(&self,q:&[u8])->Digest {
        let mut at=self.1.lock().unwrap();
        let i=*at;
        *at+=1;
        if let Some((query,d))=self.0.get(i) {
            if query==q {return *d;}
        }
        *at=usize::MAX/2;
        [0;32]
    }
}

pub fn verify(packet:&format::Signed,statement:Digest,vk:Digest,setup:&std::path::Path)->Option<()> {
    if packet.tr.len()>16384 || !format::sig_ok(&vk,&format::trace_digest(&packet.tr),&packet.sig) {return None;}
    let log=Log(&packet.tr,std::sync::Mutex::new(0));
    let o=&log;
    let (wire,reveal)=packet.pi.split_at_checked(packet.pi.len().checked_sub(59)?)?;
    let (draws,_)=public::expand(o,reveal)?;
    if draws.concat()!=std::fs::read("../../chains").ok()? {return None;}
    let mut pi=packing::unpack(wire)?;
    pi.splice(8..8, [statement,[0;32],vk].concat());
    let pos=recover9::HIGH+64*16;
    let tag:Digest=pi.get(pos..pos+32)?.try_into().ok()?;
    pi.splice(pos..pos+32,[0;144]);
    let data=compact_wire::decode(&pi)?;
    let front=front::expand(&data)?;
    let (header,reductions)=front.split_at(wire::HEADER);
    let public:Vec<_>=header.chunks_exact(8).map(|p|u64::from_le_bytes(p.try_into().unwrap())).collect();
    let (seed,opening)=data[wire::FRONT..].split_at_checked(wire::SEED)?;
    let body=[seed,reductions,opening].concat();
    let _guard=verifier::subdomain::enter(true);
    let mut rd=Reader{o,body:&body,state:Transcript::start(o,&public::seed(header,reveal)).state(),pending:vec![]};
    let root=cap(&mut rd)?;
    let samples=rd.seed(&LEVELS[0])?;
    let mut matrix=typed::Matrix::decode(&std::fs::read("../../public.bin").ok()?);
    acc::install_matrix(&mut matrix);
    let (claims,row,endpoint,rho)=shared_native::read(&mut rd,&matrix,&public)?;
    let sp=std::array::from_fn(|i|sponge::Sponge{
        point:&claims[i].point,weights:&claims[i].weights,value:claims[i].value,
    });
    let mu=rd.group(1<<62)?;
    let sum=sp[0].value+sponge::padding(&sp[0])+mu*sp[1].value+mu.square()*row.plane;
    let mut rounds=[(E::ZERO,E::ZERO);5];
    for pair in &mut rounds {*pair=(rd.word()?,rd.group(1<<63)?);}
    let (scales,value)=batch::replay(sum,rounds,rd.group(1350901668993603)?);
    let mut w=sponge::typed_weights(&row.ry);
    sponge::batch(&mut w,&sp,&row.ry,mu,&scales);
    let circuits=acc::circuits(setup);
    let extra=endpoint.bind(&circuits,rho,&mut w,statement);
    read_opening(rd,(root,samples),&w,row.private+value+extra,Some(tag))?;
    (log.1.into_inner().ok()?==packet.tr.len()).then_some(())
}
