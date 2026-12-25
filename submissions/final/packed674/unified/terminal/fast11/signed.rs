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
