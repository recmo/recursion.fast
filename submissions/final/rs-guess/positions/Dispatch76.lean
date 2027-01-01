import Disclosure76
import UnifiedSecurity
import Recovered

namespace Trial.Entry
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.Inner4Ary Packed674
open Packed674.Unified Trial.Replay
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem child_queries (h : Header) (H : ByteArray → Digest) :
    ((replay76 h).queries H).length ≤ 1624 := by
  simp only [replay76]
  split
  · simp only [OProg.queries,List.length_cons]
    have n : ((items cfg.shape).map (Shape4.queriesI4 cfg.shape.levels)).sum = 1622 := by
      decide +kernel
    generalize H (Lvm.digestBytes (H ⟨q0Inner4.toArray⟩) ++ transcriptHeader h) = st
    apply Nat.succ_le_succ
    apply Nat.succ_le_succ
    rw [← n, ← Nat.add_zero (((items cfg.shape).map (Shape4.queriesI4 cfg.shape.levels)).sum)]
    apply queries_walk4_le
    intro
    simp [OProg.queries]
  · exact Nat.zero_le _

/-- Fail closed on query exhaustion, before issuing any excess query. -/
def budget : Nat → OProg Bool → OProg Bool
  | _, .ret b => .ret b
  | 0, .query _ _ => .ret false
  | n+1, .query q f => .query q fun d => budget n (f d)

theorem budget_queries (H : ByteArray → Digest) (n : Nat) (p : OProg Bool) :
    ((budget n p).queries H).length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [budget,OProg.queries]
  | succ n ih =>
    cases p with
    | ret => exact Nat.zero_le _
    | query q f => exact Nat.succ_le_succ (ih (f (H q)))

theorem budget_seq (n : Nat) (p : OProg Bool) (t : Trace) :
    (budget n p).runSeq t = some true ↔ t.length ≤ n ∧ p.runSeq t = some true := by
  induction n generalizing p t with
  | zero => cases p <;> cases t <;> simp [budget,OProg.runSeq]
  | succ n ih =>
    cases p with
    | ret => cases t <;> simp [budget,OProg.runSeq]
    | query q f =>
      cases t with
      | nil => simp [budget,OProg.runSeq]
      | cons e t =>
        rcases e with ⟨x,d⟩
        by_cases hx : x = q <;> simp [budget,OProg.runSeq,hx,ih]

/-- Continuation after public expansion and the two transcript initialization calls. -/
abbrev Reader := Digest → Digest → Proof → Array Nat → Array Nat → Digest → OProg Bool

def seed (fourteen : Bool) (c : Digest) (wire : ByteArray) : ByteArray :=
  (if fourteen then "WHIR-P76-R14" else "WHIR-P76-R15").toUTF8 ++
  ByteArray.mk #[83,108,118,109,54,0,0,3,1,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0] ++
  digestBytes c ++ wire

-- Pad the original 159-byte query so the two chain tips occupy the
-- structured reference windows at offsets 160 and 192.
def bindEnds (q : ByteArray) (a b : Array Nat) :=
  q ++ ByteArray.mk #[0] ++ Trial.bytes 32 a[6]! ++ Trial.bytes 32 b[3]!

def boundSeed (fourteen : Bool) (c : Digest) (wire : ByteArray) (a b : Array Nat) :=
  bindEnds (seed fourteen c wire) a b

def terminal (fourteen : Bool) (read : Reader) : SProg := fun vk c pi =>
  let endAt := pi.size - 59
  let wire := pi.extract endAt pi.size
  Auth.disclosed wire fun a b =>
    .query ⟨q0Inner4.toArray⟩ fun d =>
      .query (digestBytes d ++ boundSeed fourteen c wire a b) fun st =>
        budget (Recovered.traceBound fourteen - 11) (read vk c (pi.extract 0 endAt) a b st)

-- The outer branch has already handled every B proof. Re-entering
-- sparseV here would also bring the old terminal matrix into startup.
def dispatch (fourteen : Bool) (read : Reader) : SProg := fun vk c pi =>
  if Cert.isB pi then terminal fourteen read vk c pi
  else if Unified.tag pi then Unified.verify replay76 vk c pi
  else if JointInner.tag pi then JointInner.verify vk c pi
  else VInner4Fast (guardGate4 Node.FInner4Concrete) vk c pi

theorem dispatch_eq (fourteen : Bool) (read : Reader) (vk c : Digest) (pi : Proof) :
    dispatch fourteen read vk c pi =
      if Cert.isB pi then terminal fourteen read vk c pi
      else if Unified.tag pi then Unified.verify replay76 vk c pi
      else JointInner.dispatch vk c pi := by
  cases h : Cert.isB pi with
  | true => simp only [dispatch,h,ite_true]
  | false =>
    rw [dispatch,h,JointInner.dispatch,sparse_unchanged vk c pi h,CombinedWire.VScFinal_notB vk c pi h]

theorem queries (b : Bool) (r : Reader) (vk : Digest) (H : ByteArray → Digest)
    (c : Digest) (pi : Proof) :
    ((Vwith (dispatch b r) vk c pi).queries H).length ≤ qVlvm := by
  refine V_queries_le _ H ?_ vk c pi
  intro k d p hs
  rw [dispatch_eq]
  split
  · apply Auth.disclosed_queries
    intro a z
    simp only [OProg.queries,List.length_cons]
    apply Nat.succ_le_succ
    apply Nat.succ_le_succ
    exact (budget_queries _ _ _).trans (by have := (Recovered.trace_budget b).2; omega)
  split
  · unfold Unified.verify
    cases Unified.parse p with
    | none => exact Nat.zero_le _
    | some h =>
      simp only [Joint.select]
      split_ifs <;> first | exact (child_queries _ _).trans (by decide) | exact Nat.zero_le _
  · rename_i ht
    have old := Unified.query_bound k H d p
    rw [V_S Unified.dispatch k d p hs,Unified.dispatch,ite_eq_right ht] at old
    exact old

theorem fallback (b : Bool) (r : Reader) (S : Submission)
    (hv : S.V = Vwith (dispatch b r)) (hq : S.qV = qVlvm)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  Lvm.T.complete _ S hv hq hp vk

theorem signed_child (b : Bool) (r : Reader) (S : Submission)
    (hv : S.V = Vwith (dispatch b r)) (h : Header) (J : Signed)
    (parsed : Unified.parse J.π = some h) :
    Rel (S.acc h.vk) (nodeStmt h.A h.B) (.node h.A h.B J J) ↔
      J.π.size < 2^64 ∧ J.tr.length ≤ S.qV ∧ (∀ e ∈ J.tr, e.1.size ≤ queryCap) ∧
      SigOk h.vk (traceDigest J.tr) J.σ = true ∧ (replay76 h).runSeq J.tr = some true := by
  apply Unified.outer S _ h J parsed
  intro c
  unfold Unified.parse at parsed
  split_ifs at parsed with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : ℕ) (hi : i < 8) : J.π.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, Packed674.Machine.extract_getBang_lt hi (by omega)]
  have hs : isS J.π = true := by rw [isS, byte 0 (by decide)]; decide
  have ht : Unified.tag J.π = true := by rw [Unified.tag, byte 7 (by decide)]; decide
  have hn : Cert.isB J.π = false := by rw [Cert.isB, byte 7 (by decide)]; decide
  rw [hv, V_S _ _ _ _ hs, dispatch, hn, ht]
  rfl

end Trial.Entry
