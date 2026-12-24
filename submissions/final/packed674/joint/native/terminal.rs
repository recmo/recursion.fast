struct Joint {
    q: Vec<u64>,
    low: Vec<u64>,
    inputs: Vec<[u64;25]>,
    views: [typed::Projection;2],
    header: [u8;104],
    acc: Vec<u64>,
}
thread_local! {
    static JOINT: RefCell<Option<Joint>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
unsafe extern "C" fn joint_prepare(l: &Bytes, r: &Bytes) {
    let (pi,tr) = unsafe { combine(l.parse(),r.parse()) };
    let vk: Digest = pi[96..128].try_into().unwrap();
    let previous = keccak::node_stmt(pi[64..96].try_into().unwrap(),pi[32..64].try_into().unwrap());
    let header = [vk.as_slice(), &previous, &pi[95808+24..95808+56], &131072u64.to_le_bytes()].concat();
    let header: [u8;104] = header.try_into().unwrap();
    let signer = service::Service::connect(&std::env::var("RF_ORACLE").unwrap()).unwrap();
    let qs: Vec<_> = tr.iter().map(|(q, _)| q.as_slice()).collect();
    let (answers,sig) = signer.sign(&qs);
    assert!(answers.iter().eq(tr.iter().map(|(_,a)| a)));
    assert!(format::sig_ok(&vk,&format::trace_digest(&tr),&sig));
    drop(signer);
    let mut q = vec![0;stack::WORDS];
    let inputs = stack::write(&mut q,&format::Signed {pi,tr,sig},&header);
    parallel::init();
    let setup = std::env::var_os("RF_SETUP").unwrap();
    let (acc,views) = typed::generate(&mut q,&header,setup.as_ref());
    let low = stack::embed(&q);
    JOINT.with(|s| assert!(s.replace(Some(Joint{q,low,inputs,views,header,acc})).is_none()));
}

// Borrow the backing arrays of the pinned assembly's SpongeChain.
#[unsafe(no_mangle)]
unsafe extern "C" fn joint_fill(chain:*mut Raw<[u64;25]>, dst:*mut u64, n:usize) {
    JOINT.with(|s| {
        let j = s.borrow();
        let j = j.as_ref().unwrap();
        assert_eq!(n,j.q.len());
        unsafe {
            std::ptr::copy_nonoverlapping(j.q.as_ptr(),dst,n);
            for k in [2,3] {
                let v = &*chain.add(k);
                assert_eq!(v.len,3712);
                assert!(v.len<=v.cap);
                let lanes = slice::from_raw_parts_mut(v.ptr.cast_mut(),v.len);
                if k==2 {lanes.copy_from_slice(&j.inputs);}
                else {
                    for (r,row) in lanes.iter_mut().enumerate() {
                        *row = std::array::from_fn(|l| j.q[(125+l)*4096+r]);
                    }
                }
            }
        }
    });
}

unsafe fn joint_commit(dst:*mut u64,n:usize,hdr:&[u8;840]) {
    JOINT.with(|s| {
        let j = s.borrow();
        let j = j.as_ref().unwrap();
        assert_eq!(&hdr[24..56],&j.header[64..96]);
        assert_eq!(&hdr[56..88],&j.header[32..64]);
        assert_eq!(&hdr[88..120],&j.header[..32]);
        for (x,y) in hdr[120..].chunks_exact(8).zip(&j.acc[..90]) {
            assert_eq!(u64::from_le_bytes(x.try_into().unwrap()),*y);
        }
        assert_eq!(n,j.low.len());
        unsafe {std::ptr::copy_nonoverlapping(j.low.as_ptr(),dst,n);}
    });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn joint_typed(_:usize,_:usize,a:*mut F64,na:usize,b:*mut F64,nb:usize) {
    JOINT.with(|s| {
        let j = s.borrow();
        let j = j.as_ref().unwrap();
        for ((dst,n),view) in [(a,na),(b,nb)].into_iter().zip(&j.views) {
            assert_eq!(n,view.z.len());
            unsafe {std::ptr::copy_nonoverlapping(view.z.as_ptr(),dst,n);}
        }
    });
}

#[repr(C)]
struct KClaim {
    point: Raw<E>,
    weights: Raw<E>,
    offset: usize,
    value: E,
}

#[unsafe(no_mangle)]
unsafe extern "C" fn joint_open(_:usize,ps:*const usize,bot:&KClaim,top:&KClaim,
    ry:&Raw<E>,c00:u64,c01:u64,c10:u64,c11:u64,w0:u64,w1:u64) -> ! {
    let j = JOINT.with(|s| s.take().unwrap());
    let Session {hdr,mut tr,bound,signer,start} = SESSION.with(|s|s.take().unwrap());
    let _guard = verifier::subdomain::enter(true);
    assert_eq!(unsafe{*ps},2);
    let native = unsafe { &*((*ps.add(1)+24) as *const Native) };
    let trace = unsafe {native.trace.data()};
    for item in &trace[2..] {
        let q = unsafe {item.query.data()};
        assert_eq!(&q[..32],tr.state());
        tr.absorb(&q[32+tr.pending()..]);
        tr.bind();
        assert_eq!(tr.state(),item.answer);
    }
    assert_eq!(tr.state(),native.state);
    tr.absorb(unsafe{native.pending.data()});
    let sp = [bot,top].map(|claim| {
        assert_eq!((claim.point.len,claim.weights.len),(15,1600));
        claims::Sponge{point:unsafe{claim.point.data()},weights:unsafe{claim.weights.data()},value:claim.value}
    });
    assert_eq!(ry.len,21);
    let wire = claims::Wiring{ry:unsafe{ry.data()},copy:[E::new(c00,c01),E::new(c10,c11)]};
    assert_eq!(claims::plane(&j.low,&wire),E::new(w0,w1));
    // Replayed front draws do not advance the archived chain planner.
    // The two-bit grind requires exactly pow_lane < 2^62.
    let mu = E::from_limbs(tr.ground_t(1u64 << 62));
    let ts = claims::evaluations(&j.low,&sp,&wire,mu);
    tr.absorb_e(&ts[1..].iter().map(|x|x.to_limbs()).collect::<Vec<_>>());
    // ringPartB binds the 31 evaluations before the separate nonce query.
    tr.bind();
    let mut cs = vec![tr.ground_t(1350901668993603)];
    cs.extend(tr.draws(12));
    let cs: Vec<_> = cs.into_iter().map(E::from_limbs).collect();
    assert_eq!(tr.packed_trace().len(),213);
    let mut w = claims::typed_weights(&j.views,&wire);
    let mut t = claims::dot(&w,&j.low);
    let scales = std::array::from_fn(|k| cs[12]*cs[k/8]*cs[4+k%8]);
    claims::batch(&mut w,&sp,&wire,mu,&scales);
    t += ts.into_iter().zip(scales).map(|(v,c)|v*c).sum::<E>();
    assert_eq!(claims::dot(&w,&j.low),t);
    // PACKED_TAIL
}
