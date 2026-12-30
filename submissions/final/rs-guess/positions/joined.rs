mod sponge;
include!("front_table.rs");
const EXTRA:bool=true;
mod sponge_gkr;
mod batch;
use sponge_gkr::Claim;
use primitives::{multilinear::eq_table,transcript::ProverState};
mod stack {
    pub const ACTIVE:usize=3712;
    pub const ROWS:usize=2496;
    pub const TRACE:usize=2038;
    pub const STREAM:usize=79*4096;
    pub fn cell(m:usize,l:usize,r:usize)->usize {(25*m+l)*ROWS+r.min(ROWS-1)}
    pub fn x_cell(r:usize,l:usize)->usize {77*4096+17*r+l}
    pub fn state(q:&[u64],m:usize,r:usize)->[u64;25]{std::array::from_fn(|l|q[cell(m,l,r)])}
}
use stack::*;
fn endpoint(inputs:&[[u64;25]],q:&[u64],c:&Claim,kind:usize)->E {
    let weights=eq_table(&c.point);
    let mut total=E::ZERO;
    for m in [0..4,0..5,4..5][kind].clone(){
        for r in 0..ACTIVE {
            let words=if kind!=1 && m==0 {inputs[r]} else {state(q,m+usize::from(kind==1)-1,r)};
            let mut value=E::ZERO;
            for (i,mut bits) in words.into_iter().enumerate(){
                while bits!=0 {
                    value+=c.weights[64*i+bits.trailing_zeros() as usize];
                    bits&=bits-1;
                }
            }
            total+=value*weights[m*4096+r];
        }
    }
    total
}
fn fixture(trace:&[u8],seed:u64)->(Vec<u64>,Vec<[u64;25]>) {
    use keccak256::{RC,PI,RHO};
    let mut bytes=vec![b'T'];
    bytes.extend(trace);
    let digest=keccak256::hash(&bytes);
    assert_eq!(bytes.len(),34643*8);
    bytes.push(1);
    bytes.resize(TRACE*136,0);
    *bytes.last_mut().unwrap()|=128;
    let mut q=vec![0;1<<19];
    let mut inputs=vec![];
    let mut a=[0u64;25];
    for r in 0..ROWS {
        if r>=TRACE {a=[0;25];}
        for i in 0..17 {
            let j=r*17+i;
            if r<TRACE {
                let w=u64::from_le_bytes(bytes[j*8..j*8+8].try_into().unwrap());
                a[i]^=w;
                if j<34643 {q[STREAM+j]=w;}
            } else if r<TRACE+450 {
                // Separate permutation fixtures in place of authentication.
                a[i]=seed.wrapping_mul(1234567)^(j as u64);
                q[x_cell(r-TRACE,i)]=a[i];
            }
        }
        inputs.push(a);
        let mut reference=a;
        keccak256::keccak_f(&mut reference);
        for (m,chunk) in RC.chunks(5).enumerate(){
            for &rc in chunk {
                let c:[u64;5]=std::array::from_fn(|i|(0..5).fold(0,|v,y|v^a[5*y+i]));
                let mut b=[0;25];
                for i in 0..25 {b[PI[i]]=(a[i]^c[(i+4)%5]^c[(i+1)%5].rotate_left(1)).rotate_left(RHO[i]);}
                for i in 0..25 {a[i]=b[i]^(!b[i/5*5+(i+1)%5]&b[i/5*5+(i+2)%5]);}
                a[0]^=rc;
            }
            for i in 0..25 {q[cell(m,i,r)]=a[i];}
        }
        assert_eq!(a,reference);
        if r+1==TRACE {assert_eq!(keccak256::digest_of(&a),digest);}
    }
    inputs.resize(ACTIVE,[0;25]);
    (q,inputs)
}
fn transcript<'a>(o:&'a dyn Oracle,reveal:&[u8])->Transcript<'a>{
    let mut header=b"trial/5/76/344".to_vec();
    header.extend(reveal);
    Transcript::start(o,&header).forbid(vec![16,69,133,261])
}
fn sp(claims:&[Claim;3])->[sponge::Sponge<'_>;3]{
    std::array::from_fn(|i|sponge::Sponge{point:&claims[i].point,weights:&claims[i].weights,value:claims[i].value})
}
fn weights(c:&[sponge::Sponge;3],mu:E,scales:&[E;32])->Vec<E>{
    let mut w=vec![E::ZERO;1<<20];
    sponge::batch(&mut w,c,&[],mu,scales);
    w
}
fn verify(o:&dyn Oracle,reveal:&[u8],front:&[u8],compact:&[u8])->Option<()>{
    let front=unpack_front(front,EXTRA)?;
    let mut body=compact_wire::decode(compact)?;
    body.splice(wire::SEED..wire::SEED,front.iter().copied());
    let mut rd=Reader{o,body:&body,state:transcript(o,reveal).state(),pending:vec![]};
    let initial=(cap(&mut rd)?,rd.seed(&LEVELS[0])?);
    let claims=sponge_gkr::read(&mut rd)?;
    let c=sp(&claims);
    let mu=rd.group(1<<62)?;
    let total=c[0].value+sponge::padding(&c[0])+mu*c[1].value+mu.square()*c[2].value;
    let mut rounds=[(E::ZERO,E::ZERO);5];
    for r in &mut rounds {*r=(rd.word()?,rd.group(1<<63)?);}
    let (scales,target)=batch::replay(total,rounds,rd.group(1350901668993603)?);
    let w=weights(&c,mu,&scales);
    read_opening(rd,initial,&w,target)
}
fn main(){
    parallel::set_num_threads(8);
    parallel::init();
    let _guard=verifier::subdomain::enter(true);
    let o:&dyn Oracle=Box::leak(Box::new(oracle::Local::keyed(&[7;32])));
    if std::env::args().nth(1).as_deref()==Some("--read"){
        // Parse just the serialized trial. No original stack or prover state.
        let pi=std::fs::read(std::env::args().nth(2).unwrap()).unwrap();
        let parse=|bytes:&[u8]|->Option<()>{
            let (reveal,rest)=bytes.split_at_checked(if EXTRA {59} else {0})?;
            let (front,opening)=rest.split_at_checked(if EXTRA {4563} else {3549})?;
            verify(o,reveal,front,opening)
        };
        assert!(parse(&pi).is_some());
        assert!(parse(&pi[..pi.len()-1]).is_none());
        let mut extra=pi;
        extra.push(0);
        assert!(parse(&extra).is_none());
        eprintln!("serialized replay passed, truncation and trailing byte rejected");
        return;
    }
    let dir=std::path::PathBuf::from(std::env::args().nth(1).unwrap());
    let seed=std::env::args().nth(2).unwrap().parse::<u64>().unwrap();
    let trace=std::fs::read(dir.join("joint.trace")).unwrap();
    let mut reveal=std::fs::read(dir.join("reveal")).unwrap();
    assert_eq!(reveal.len(),59);
    let (q,inputs)=fixture(&trace,seed);
    let start=Instant::now();
    use verifier::subdomain::{contract,expand};
    let low:Vec<_>=q.iter().flat_map(|&x|{
        let v=contract(x);
        [expand(v&0xffff_ffff),expand(v>>32)]
    }).collect();
    let mut tr=transcript(o,&reveal);
    let bound=bind(&mut tr,commit(o,&low));
    assert_eq!(tr.body_len(),wire::SEED);
    let mut ps=ProverState::v6(tr);
    let now=Instant::now();
    let claims=sponge_gkr::prove(&mut ps,&inputs,&q);
    let tr=ps.chain().unwrap();
    eprintln!("GKR {:?} {} bytes",now.elapsed(),tr.body_len()-wire::SEED);
    let c=sp(&claims);
    let mu=E::from_limbs(tr.ground_t(1<<62));
    let ts=sponge::evaluations(&low,&c,&[],mu);
    let (scales,target)=batch::reduce(tr,ts);
    let w=weights(&c,mu,&scales);
    assert_eq!(target,sponge::dot(&w,&low));
    let end=tr.body_len();
    let sizes=open(tr,bound,&w,target);
    let (mut body,_)=ps.into_v6();
    let logical_front=body.drain(wire::SEED..end).collect::<Vec<_>>();
    let mut front=pack_front(&logical_front,EXTRA).expect("out of range front nonce");
    assert_eq!(unpack_front(&front,EXTRA).unwrap(),logical_front);
    let logical=wire::assemble(&[],&body,sizes);
    let mut compact=compact_wire::encode(&logical).unwrap();
    eprintln!("prove {:?} front {} opening {} siblings {:?} total with reveal {}",start.elapsed(),front.len(),compact.len(),sizes,reveal.len()+front.len()+compact.len());
    if let Some(dir)=std::env::var_os("OUTPUT_DIR"){
        let path=std::path::Path::new(&dir);
        std::fs::write(path.join("trial.bin"),[reveal.as_slice(),&front,&compact].concat()).unwrap();
    }
    for (i,c) in claims.iter().enumerate(){assert_eq!(c.value,endpoint(&inputs,&q,c,i));}
    let capture=signed::Capture(o,std::sync::Mutex::new(vec![]));
    let start=Instant::now();
    assert!(verify(&capture,&reveal,&front,&compact).is_some());
    eprintln!("dense replay {:?} queries {}",start.elapsed(),capture.1.into_inner().unwrap().len());
    for i in [0,64,front.len()-1] {
        front[i]^=1; assert!(verify(o,&reveal,&front,&compact).is_none()); front[i]^=1;
    }
    for i in [0,compact.len()/2,compact.len()-1] {
        compact[i]^=1; assert!(verify(o,&reveal,&front,&compact).is_none()); compact[i]^=1;
    }
    if EXTRA {reveal[0]^=1;} else {front[0]^=2;}
    assert!(verify(o,&reveal,&front,&compact).is_none());
    eprintln!("checked endpoints and seven mutations");
}
