import JointLayout

namespace Packed674.JointInner
open RecursionFast Lvm.T Lvm6 Lvm6.Inner4Ary Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 10000

/-- Reuse the two stream slots from the packed stack and only its first
    signature slot. The second signature slot does not enter the witness. -/
def streamA (q : Stack) := Q.decode6 planPure4_t7 (wsB0 q)
def streamB (q : Stack) := Q.decode6 planLeaf4_t8 (wsB1 q)

def packet (q : Stack) := fromTrace (streamA q) (streamB q) (sigB0 q)

def output (x : Hdr) (q : Stack) : Wit :=
  .node x.c' (leafStmt x.h x.n.toNat) (packet q) (packet q)

theorem depends_only_on_streams (x : Hdr) (q r : Stack)
    (l : wsB0 q = wsB0 r) (s : wsB1 q = wsB1 r) (w : sigB0 q = sigB0 r) :
    output x q = output x r := by
  simp only [output, packet, streamA, streamB, l, s, w]

/-- Obligations for the new terminal wiring. These are deliberately
    separate from the previous terminal's two-signature Good_B. -/
structure Checked (vk : Digest) (x : Hdr) (q : Stack) (p : Pair) : Prop where
  previous : p.a = x.c'
  root : Lvm.digestAt p.right 24 = x.h
  count : x.n.toNat = 2^17
  read : parse (packet q).π = some p
  nx : (streamA q).length = 886
  ny : (streamB q).length = 1226
  cap : ∀ e ∈ streamA q ++ streamB q, e.1.size ≤ queryCap
  signed : SigOk vk (traceDigest (streamA q ++ streamB q)) (sigB0 q) = true
  left : (inner vk p.a p.left).runSeq (streamA q) = some true
  right : (inner vk p.b p.right).runSeq (streamB q) = some true

theorem node_of_checked (S : Submission) (vk c : Digest) (x : Hdr) (q : Stack) (p : Pair)
    (hV : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (h : Checked vk x q p) :
    Rel (S.acc vk) c (output x q) := by
  rw [hc]
  exact header_node S vk p (streamA q) (streamB q) (sigB0 q) hV hq x.c' x.h x.n.toNat
    h.previous h.root h.count h.read h.nx h.ny h.cap h.signed h.left h.right

end Packed674.JointInner
