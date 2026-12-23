import JointDispatch

namespace Packed674.JointInner
open RecursionFast Lvm.T
set_option autoImplicit false

/-- In the final header the right child's root and count are already
    available. Constrain them directly instead of hashing a second time. -/
theorem header_node (S : Submission) (vk : Digest) (p : Pair) (x y : Trace) (sig : Sig)
    (hV : S.V = Vwith dispatch) (hq : S.qV = qVlvm)
    (a h : Digest) (n : Nat) (ha : p.a = a)
    (root : Lvm.digestAt p.right 24 = h) (count : n = 2^17)
    (read : parse (fromTrace x y sig).π = some p)
    (nx : x.length = 886) (ny : y.length = 1226) (cap : ∀ e ∈ x ++ y, e.1.size ≤ queryCap)
    (signed : SigOk vk (traceDigest (x ++ y)) sig = true)
    (left : (inner vk p.a p.left).runSeq x = some true)
    (right : (inner vk p.b p.right).runSeq y = some true) :
    Rel (S.acc vk) (nodeStmt a (leafStmt h n))
      (.node a (leafStmt h n) (fromTrace x y sig) (fromTrace x y sig)) := by
  have hb : p.b = leafStmt h n := by rw [Pair.b, root, count]
  rw [← ha, ← hb]
  apply shared_witness S vk p x y sig read _ _ cap signed left right
  · intro c
    have hs : isS (fromTrace x y sig).π = true := by
      simp [isS, fromTrace, Array.getD_eq_getD_getElem?, Array.getElem?_append, sByte]
      rw [ite_eq_left (by decide : 0 < "SJoint01".utf8ByteSize)]; decide
    have ht : tag (fromTrace x y sig).π = true := by
      simp [tag, fromTrace, Array.getD_eq_getD_getElem?, Array.getElem?_append]
      rw [ite_eq_left (by decide : 7 < "SJoint01".utf8ByteSize)]; decide
    rw [hV, V_S dispatch vk c _ hs, dispatch, ite_eq_left ht]
  · rw [hq, List.length_append, nx, ny]; decide

namespace Layout

def blocks (bytes : Nat) := (1 + bytes) / 136 + 1
def startKey := 2752 + 399
def startPath := startKey + 32
def nodeRow := startPath + 16
def continues (row : Nat) : Prop :=
  (0 < row ∧ row < 2752) ∨ (startKey < row ∧ row < startPath)

theorem schedule (x y : Trace) (hx : (traceBytes x).length = 158063)
    (hy : (traceBytes y).length = 216191) :
    blocks (traceBytes (x ++ y)).length = 2752 ∧
    blocks (traceBytes x).length + blocks (traceBytes y).length = 2753 ∧
    nodeRow + 1 = 25 * 128 ∧ 24 * 128 < nodeRow + 1 := by
  have he : traceBytes (x ++ y) = traceBytes x ++ traceBytes y := by
    simp [traceBytes]
  rw [he, List.length_append, hx, hy]
  decide

theorem continuation_bounds {r : Nat} (h : continues r) : 1 ≤ r ∧ r < 25 * 128 := by
  unfold continues startPath startKey at h
  omega

end Layout
end Packed674.JointInner
