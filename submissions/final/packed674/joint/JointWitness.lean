import JointInner

namespace Packed674.JointInner
open RecursionFast Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Ordered replay consumes exactly the two sections, including repeats. -/
theorem append_replay (left right : OProg Bool) (x y : Trace)
    (hx : left.runSeq x = some true) (hy : right.runSeq y = some true) :
    (left.bind fun b => if b then right else .ret false).runSeq (x ++ y) = some true := by
  induction left generalizing x with
  | ret b =>
    cases x <;> cases b <;> simp_all [OProg.runSeq, OProg.bind]
  | query q k ih =>
    cases x with
    | nil => simp [OProg.runSeq] at hx
    | cons e xs =>
      obtain ⟨q',a⟩ := e
      simp only [OProg.runSeq, Option.ite_none_right_eq_some] at hx
      obtain ⟨rfl,hx⟩ := hx
      simpa only [List.cons_append, OProg.bind, OProg.runSeq, ite_true] using ih a xs hx

/-- The outer circuit only needs two trace segments and one signature.
    The two argument bodies can be derived from the trace, with neither
    component signature in the witness. -/
def fromTrace (x y : Trace) (sig : Sig) : Signed :=
  ⟨"SJoint01".toUTF8 ++ reassemble4 planPure4_t7 x ++ reassemble4 planLeaf4_t8 y, x ++ y, sig⟩

theorem shared_witness (S : Submission) (vk : Digest) (p : Pair) (x y : Trace) (sig : Sig)
    (read : parse (fromTrace x y sig).π = some p)
    (dispatch : ∀ c, S.V vk c (fromTrace x y sig).π = verify vk c (fromTrace x y sig).π)
    (len : (x ++ y).length ≤ S.qV) (cap : ∀ e ∈ x ++ y, e.1.size ≤ queryCap)
    (signed : SigOk vk (traceDigest (x ++ y)) sig = true)
    (left : (inner vk p.a p.left).runSeq x = some true)
    (right : (inner vk p.b p.right).runSeq y = some true) :
    Rel (S.acc vk) (nodeStmt p.a p.b)
      (.node p.a p.b (fromTrace x y sig) (fromTrace x y sig)) := by
  apply (one_check S vk _ p read dispatch).mpr
  have n : (fromTrace x y sig).π.size = 225256 := by
    by_contra h
    simp [parse, h] at read
  exact ⟨by rw [n]; decide, len, cap, signed, append_replay _ _ x y left right⟩

end Packed674.JointInner
