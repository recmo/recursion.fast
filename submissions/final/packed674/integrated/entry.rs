//! Single-process handoff from the archived B prover to the packed opening.
//! All native layout assumptions below are pinned to the assembly hashes in splice.py.
use super::*;
use std::cell::RefCell;
use std::io::Write;
use std::slice;

#[repr(C)]
struct Raw<T> {
    cap: usize,
    ptr: *const T,
    len: usize,
}
impl<T> Raw<T> {
    // All pointers are borrowed from the current #674 call frame. The adapter
    // never passes their ownership to the separately linked Rust allocator.
    unsafe fn data(&self) -> &[T] {
        assert!(self.len <= self.cap);
        if self.len == 0 { return &[]; }
        unsafe { slice::from_raw_parts(self.ptr, self.len) }
    }
}

#[repr(C)]
struct Item {
    query: Raw<u8>,
    answer: Digest,
}
#[repr(C)]
struct Native {
    pending: Raw<u8>,
    body: Raw<u8>,
    trace: Raw<Item>,
    forbidden: Raw<usize>,
    oracle: *const u8,
    vtable: *const u8,
    state: Digest,
}
#[repr(C)]
struct Point {
    point: Raw<E>,
    off: usize,
    scale: E,
}
#[repr(C)]
struct Lane {
    low: Raw<E>,
    gamma: Raw<E>,
    index: usize,
    scale: E,
}
#[repr(C)]
struct Ring {
    point: Raw<E>,
    off: usize,
    weights: [E; 128],
}
#[repr(C)]
struct Terms {
    points: Raw<Point>,
    lanes: Raw<Lane>,
    rings: Raw<Ring>,
    target: E,
}
const _: () = {
    assert!(size_of::<Item>() == 56 && size_of::<Point>() == 48);
    assert!(size_of::<Lane>() == 72 && size_of::<Ring>() == 2080 && size_of::<Terms>() == 88);
    assert!(std::mem::offset_of!(Native, state) == 112);
};

struct Session {
    hdr: [u8; 840],
    tr: Transcript<'static>,
    bound: Bound,
    signer: Option<&'static service::Service>,
    start: Instant,
}
thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

fn hex(s: &str) -> Digest {
    let v = s.trim();
    assert_eq!(v.len(),64);
    std::array::from_fn(|i| u8::from_str_radix(&v[2*i..2*i+2],16).unwrap())
}

// This function is called exactly once, after go and after both children are signed.
#[unsafe(no_mangle)]
unsafe extern "C" fn packed_begin(stack: *const u64, n: usize, hdr: *const [u8;840]) {
    let start = Instant::now();
    assert_eq!(n,1 << 21);
    let hdr = unsafe { *hdr };
    assert!(hdr.starts_with(b"Slvm6\0\0\x03"));
    let stack = unsafe { slice::from_raw_parts(stack, n) };
    parallel::init();
    let _guard = verifier::subdomain::enter(true);
    let signer: Option<&'static service::Service> = std::env::var("RF_ORACLE").ok()
        .map(|path| &*Box::leak(Box::new(service::Service::connect(&path).unwrap())));
    let oracle: &'static dyn Oracle = match std::fs::read_to_string("oracle.key") {
        Ok(s) => Box::leak(Box::new(oracle::Local::keyed(&hex(&s)))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => signer.expect("missing service"),
        Err(e) => panic!("read oracle.key: {e}"),
    };
    let mut tr = Transcript::start(oracle,&hdr).forbid(vec![16,69,261]);
    let bound = bind(&mut tr, commit(oracle, stack));
    assert_eq!(tr.pending(),96);
    assert_eq!(tr.trace_len(),32);
    SESSION.with(|s| assert!(s.replace(Some(Session { hdr, tr, bound, signer, start })).is_none()));
}

#[unsafe(no_mangle)]
unsafe extern "C" fn packed_seed(native: *mut Native) {
    let native = unsafe { &mut *native };
    SESSION.with(|s| {
        let session = s.borrow();
        let tr = &session.as_ref().unwrap().tr;
        assert_eq!((native.pending.len,native.body.len,native.trace.len),(0,0,2));
        assert_eq!(native.state, tr.packed_header_state());
        let seed = Box::leak(Box::new(tr.packed_seed_bytes()));
        native.pending = Raw { cap:96, ptr:seed.as_ptr(), len:96 };
        native.state = tr.state();
    });
}

#[unsafe(no_mangle)]
static mut packed_active: u8 = 0;

// The two claims are borrowed for the remainder of this single terminal proof.
// The original WHIR opening and its claim destructor are never entered.
#[unsafe(no_mangle)]
unsafe extern "C" fn packed_claims(_native: *const Native, frob: *const [u8;152],
                                  typed: *const Raw<[u8;152]>) -> *const [u8;152] {
    let typed = unsafe { (*typed).data() };
    assert_eq!(typed.len(),1);
    unsafe { packed_active = 1; }
    Box::leak(Box::new([typed[0],unsafe { *frob }])).as_ptr()
}

unsafe fn weights(t: &Terms, bits: usize) -> Vec<E> {
    assert!(bits <= 21);
    let mut w = vec![E::ZERO;1 << 21];
    for p in unsafe { t.points.data() } {
        let pt = unsafe { p.point.data() };
        let len = 1 << pt.len();
        assert_eq!(p.off % len,0);
        for (x,y) in w[p.off..p.off+len].iter_mut().zip(native::eq_table(pt,p.scale)) {
            *x += y;
        }
    }
    for l in unsafe { t.lanes.data() } {
        let low = unsafe { l.low.data() };
        let gamma = unsafe { l.gamma.data() };
        assert_eq!(low.len()*gamma.len(),1 << bits);
        let off = l.index << bits;
        for (dst,&g) in w[off..off+(1 << bits)].chunks_exact_mut(low.len()).zip(gamma) {
            if g == E::ZERO { continue }
            let scale = l.scale*g;
            for (x,&y) in dst.iter_mut().zip(low) { *x += scale*y; }
        }
    }
    for ring in unsafe { t.rings.data() } {
        let pt = unsafe { ring.point.data() };
        let len = 1 << pt.len();
        assert_eq!(ring.off%len,0);
        for (x,v) in w[ring.off..ring.off+len].iter_mut().zip(native::eq_table(pt,E::ONE)) {
            let mut raw = v.c0 as u128 | (v.c1 as u128) << 64;
            while raw != 0 {
                *x += ring.weights[raw.trailing_zeros() as usize];
                raw &= raw-1;
            }
        }
    }
    w
}

#[unsafe(no_mangle)]
unsafe extern "C" fn packed_finish(terms: *const Terms, native: *const Native, bits: usize) -> ! {
    let Session { hdr, mut tr, bound, signer, start } = SESSION.with(|s| s.take().unwrap());
    let _guard = verifier::subdomain::enter(true);
    let native = unsafe { &*native };
    let terms = unsafe { &*terms };
    let w = unsafe { weights(terms,bits) };
    let t = terms.target;
    let trace = unsafe { native.trace.data() };
    assert_eq!(trace.len(),2+181);
    let start_body = tr.body_len();
    assert_eq!(start_body,136);
    for item in &trace[2..] {
        let q = unsafe { item.query.data() };
        assert_eq!(&q[..32],tr.state());
        tr.absorb(&q[32+tr.pending()..]);
        tr.bind();
        assert_eq!(tr.state(),item.answer);
    }
    assert_eq!(tr.state(),native.state);
    let state = tr.state();
    let opening = tr.body_len();
    assert_eq!(opening,136+7256-840);
    let oracle = tr.oracle();
    let prefix = tr.packed_trace();
    let initial = (bound.commitment.tree.nodes[1],bound.samples.clone());
    let path_sizes = open(&mut tr,bound,&w,t);
    let (body,_) = tr.finish();
    let front = front::pack(&[hdr.as_slice(),&body[136..opening]].concat()).unwrap();
    let interleaved = [front.as_slice(),&body[..136],&body[opening..]].concat();
    let pi = wire::paths_last(&interleaved, path_sizes, wire::FRONT);
    let capture = signed::Capture(oracle,std::sync::Mutex::new(prefix));
    let rd = Reader { o:&capture, body:&pi[wire::FRONT+wire::SEED..], state, pending:vec![] };
    read_opening(rd,initial,&w,t).expect("packed opening self-check");
    let trace = capture.1.into_inner().unwrap();
    eprintln!("packed674 {} proof bytes {} queries {:?}",pi.len(),trace.len(),start.elapsed());
    let signer = signer.expect("missing signing service");
    let qs = trace.iter().map(|(q,_)| q.as_slice()).collect::<Vec<_>>();
    let (answers,sig) = signer.sign(&qs);
    assert!(answers.iter().eq(trace.iter().map(|(_,a)| a)));
    let vk = hex(&std::fs::read_to_string("vk.hex").unwrap());
    assert!(format::sig_ok(&vk,&format::trace_digest(&trace),&sig));
    let signed = format::to_file(&format::Signed { pi, tr:trace, sig });
    std::fs::write("proof.bin",signed).unwrap();
    let mut stdout = std::io::stdout().lock();
    stdout.write_all(b"done\n").unwrap();
    stdout.flush().unwrap();
    std::process::exit(0);
}
