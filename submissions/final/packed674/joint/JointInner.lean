import Joint
import PackedInner
import RecursionFast.Library.Oracle

namespace Packed674.JointInner
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Whir4Ext Packed674.Machine
set_option autoImplicit false
set_option maxRecDepth 8000

structure Pair where
  left : Proof
  right : Proof

def Pair.a (p : Pair) : Digest := nodeStmt (digestAt p.left 56) (digestAt p.left 24)
def Pair.b (p : Pair) : Digest := leafStmt (digestAt p.right 24) (2^17)

def valid (p : Pair) : Bool :=
  isS p.left && !Cert.isB p.left && isS p.right && !Cert.isB p.right &&
  (u64At p.left 8 == 1 || u64At p.left 8 == 2) && u64At p.right 8 == 0

def parse (pi : Proof) : Option Pair :=
  if pi.size != 225256 || pi.extract 0 8 != "SJoint01".toUTF8 then none
  else
    let p : Pair := ⟨pi.extract 8 95808, pi.extract 95808 225256⟩
    if valid p then some p else none

def inner := VInner4Fast (guardGate4 FInner4Concrete)

/-- The requested statement selects a witness at extraction time only.
    Both paths verify the entire ordered pair with identical queries. -/
def core (vk : Digest) (p : Pair) : OProg Bool :=
  (inner vk p.a p.left).bind fun ok =>
    if ok then inner vk p.b p.right else .ret false

def verify (vk c : Digest) (pi : Proof) : OProg Bool :=
  match parse pi with
  | none => .ret false
  | some p => Joint.select p.a p.b c (core vk p)

theorem one_check (S : Submission) (vk : Digest) (s : Signed) (p : Pair)
    (read : parse s.π = some p) (dispatch : ∀ c, S.V vk c s.π = verify vk c s.π) :
    Rel (S.acc vk) (nodeStmt p.a p.b) (.node p.a p.b s s) ↔
      s.π.size < 2^64 ∧ s.tr.length ≤ S.qV ∧ (∀ e ∈ s.tr, e.1.size ≤ queryCap) ∧
      SigOk vk (traceDigest s.tr) s.σ = true ∧ (core vk p).runSeq s.tr = some true :=
  Joint.single_replay S vk p.a p.b s (core vk p) (fun c => by rw [dispatch, verify, read])

theorem cost (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((verify vk c pi).queries H).length ≤ 2880 := by
  unfold verify
  split
  · simp [OProg.queries]
  next p _ =>
    unfold Joint.select
    split
    · rw [core, OProg.queries_bind, List.length_append]
      refine Nat.add_le_add (VInner4Fast_queries_le (guardGate4 FInner4Concrete) H vk p.a p.left) (show _ ≤ 1440 from ?_)
      split
      · exact VInner4Fast_queries_le (guardGate4 FInner4Concrete) H vk p.b p.right
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem core_log (vk : Digest) (p : Pair) (L : Log) :
    (core vk p).runLog L = some true ↔
      (inner vk p.a p.left).runLog L = some true ∧
      (inner vk p.b p.right).runLog L = some true := by
  rw [core, Lvm6.CompactB.OProg.runLog_bind]
  cases (inner vk p.a p.left).runLog L with
  | none => simp
  | some b => cases b <;> simp [OProg.runLog]

private theorem valid_of_filter (x p : Pair)
    (h : (if valid x then some x else none) = some p) : valid p = true := by
  split at h
  · rwa [← Option.some.inj h]
  · cases h

theorem parsed {pi : Proof} {p : Pair} (h : parse pi = some p) : valid p = true := by
  unfold parse at h
  split at h
  · cases h
  · exact valid_of_filter ⟨pi.extract 8 95808, pi.extract 95808 225256⟩ p h

/-- Only one component extractor is run. Its statement is the original
    request, so the extractor does not take vk or trust a signed trace. -/
noncomputable def extract (terminal : XIR) (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  match parse pi with
  | none => none
  | some p => extractor terminal (accV succinct) c (if c = p.a then p.left else p.right) L

theorem extract_ok (terminal : XIR) {vk c : Digest} {pi : Proof} {L : Log}
    (cap : L.length ≤ logCap) (good : ¬ FullBad L) (budget : μI_inner4 L < 1)
    (ok : (verify vk c pi).runLog L = some true) :
    ∃ w, extract terminal c pi L = some w ∧ Rel (accV succinct vk) c w := by
  unfold verify at ok
  cases h : parse pi with
  | none => simp [h, OProg.runLog] at ok
  | some p =>
    simp only [h] at ok
    have vi := parsed h
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at vi
    obtain ⟨⟨⟨⟨⟨hl,hnl⟩,hr⟩,hnr⟩,_⟩,_⟩ := vi
    unfold Joint.select at ok
    split at ok
    next member =>
      obtain ⟨l,r⟩ := (core_log vk p L).mp ok
      simp only [extract, h]
      by_cases first : c = p.a
      · subst c
        simpa only [ite_true] using inner4_branch_extract terminal cap good budget hl hnl l
      · have second := member.resolve_left first
        subst c
        simpa only [ite_eq_right first] using inner4_branch_extract terminal cap good budget hr hnr r
    · simp [OProg.runLog] at ok

open scoped NNReal Classical

/-- Both components use the same potential, which covers all statements on
    one log. No independence assumption or second error charge is needed. -/
noncomputable def state (terminal : XIR) (vk : Digest) :
    KState (Rel (accV succinct vk)) (verify vk) (extract terminal)
      (ε4_nn + (fullBadCount4 logCap : ℝ≥0) / 2^256) where
  μ L := if FullBad4 L then 1 else μI_inner4 L
  empty := by simp [not_fullBad4_nil, μI_inner4_empty]
  step := (kstateInner4 (inner4B34Obligations vk).toBound).step
  final L c pi cap h ok := by
    have clean : ¬ FullBad4 L := by intro bad; simp [bad] at h
    have small : μI_inner4 L < 1 := by simpa [clean] using h
    exact extract_ok terminal cap (UnifiedPot.not_fullBad_of_not_fullBad4 clean) small ok

theorem secure (terminal : XIR) (vk : Digest) :
    KS (Rel (accV succinct vk)) (verify vk) (extract terminal) errorCap 2880 := by
  have bound : ε4_nn + (fullBadCount4 logCap : ℝ≥0) / 2^256 ≤ errorCap := by
    apply UnifiedPot.ε4_plus_fullBad_le.trans
    unfold errorCap
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  exact ((state terminal vk).mono bound).ks (fun H => cost H vk)

end Packed674.JointInner
