// Sign only the reader's queries. Commitment construction and nonce search
// are outside the trace. Replay below has neither a service nor an oracle key.
use super::*;
use std::sync::Mutex;
pub(super) struct Capture<'a>(pub(super) &'a dyn Oracle, pub(super) Mutex<fs6::Trace>);
impl Oracle for Capture<'_> {
    fn name(&self) -> &'static str {
        "capture"
    }
    fn ask(&self, q: &[u8]) -> Digest {
        let d = self.0.ask(q);
        self.1.lock().unwrap().push((q.to_vec(), d));
        d
    }
}
struct Replay<'a>(Mutex<&'a [(Vec<u8>, Digest)]>);
impl Oracle for Replay<'_> {
    fn name(&self) -> &'static str {
        "trace"
    }
    fn ask(&self, q: &[u8]) -> Digest {
        let mut rest = self.0.lock().unwrap();
        let (entry, tail) = rest.split_first().expect("missing trace entry");
        assert_eq!(q, &entry.0);
        *rest = tail;
        entry.1
    }
}
pub fn run(socket: &str, o: &dyn Oracle, weights: &[E], target: E, body: &[u8], path: &str) {
    let signer = service::Service::connect(socket).unwrap();
    let vk = signer.vk();
    let capture = Capture(o, Mutex::new(vec![]));
    assert!(verify(&capture, weights, target, body).is_some());
    let tr = capture.1.into_inner().unwrap();
    let qs = tr.iter().map(|x| x.0.as_slice()).collect::<Vec<_>>();
    assert!(qs.len() <= 16384 && qs.iter().all(|q| q.len() <= 1 << 20));
    let (answers, sig) = signer.sign(&qs);
    assert_eq!(answers, tr.iter().map(|x| x.1).collect::<Vec<_>>());
    let file = format::to_file(&format::Signed {
        pi: body.to_vec(),
        tr,
        sig,
    });
    let start = Instant::now();
    let p = format::from_file(&file).unwrap();
    assert_eq!(p.pi, body, "signing changed the paths-last proof");
    assert!(format::sig_ok(&vk, &format::trace_digest(&p.tr), &p.sig));
    let replay = Replay(Mutex::new(&p.tr));
    assert!(verify(&replay, weights, target, &p.pi).is_some());
    assert!(replay.0.into_inner().unwrap().is_empty());
    eprintln!(
        "signature + trace {:?}, {} queries, {} file bytes",
        start.elapsed(),
        p.tr.len(),
        file.len()
    );
    std::fs::write(format!("{path}.signed"), file).unwrap();
}

// Re-evaluate the dense fixture weights against a captured trace without
// regenerating commitments. The caller runs signature checks separately.
pub fn check_projection(path: &str, weights: &[E], target: E) {
    let file = std::fs::read(path).unwrap();
    let p = format::from_file(&file).unwrap();
    let replay = Replay(Mutex::new(&p.tr));
    assert!(verify(&replay, weights, target, &p.pi).is_some());
    assert!(replay.0.into_inner().unwrap().is_empty());
}
