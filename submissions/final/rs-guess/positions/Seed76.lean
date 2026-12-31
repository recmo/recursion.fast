import Dispatch76
import CompactBVerify

namespace Trial.Entry
open RecursionFast Lvm Lvm6 Lvm6.CompactB Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem seed_injective {b b' : Bool} {c c' d d' : Digest} {w w' : ByteArray}
    (h : digestBytes d ++ seed b c w = digestBytes d' ++ seed b' c' w') :
    d = d' ∧ b = b' ∧ c = c' ∧ w = w' := by
  obtain ⟨hd,h⟩ := Whir4Ext.Transcript.digestBytes_append_inj h
  let header (f : Bool) := seed f zeroDigest ByteArray.empty |>.extract 0 36
  have eq (f : Bool) (x : Digest) (y : ByteArray) :
      seed f x y = header f ++ (digestBytes x ++ y) := by
    unfold seed
    rw [ByteArray.append_assoc]
    cases f <;> rfl
  rw [eq,eq] at h
  have sz (f : Bool) : (header f).size = 36 := by cases f <;> decide
  have head : header b = header b' := by
    have front (f : Bool) (y : ByteArray) : (header f ++ y).extract 0 36 = header f := by
      rw [ByteArray.extract_append_left_exact _ _ _ _ (sz f).ge, ← sz f, ByteArray.extract_zero_size]
    simpa only [front] using congrArg (fun z : ByteArray => z.extract 0 36) h
  have hb : b = b' := by
    revert head
    cases b <;> cases b' <;> decide
  subst b'
  have tail (y : ByteArray) : (header b ++ y).extract 36 (header b ++ y).size = y := by
    rw [ByteArray.extract_append_right_exact _ _ _ _ (sz b).le, ByteArray.size_append,
      sz, Nat.sub_self, Nat.add_sub_cancel_left, ByteArray.extract_zero_size]
  have rest := congrArg (fun z : ByteArray => z.extract 36 z.size) h
  simp only [tail] at rest
  exact ⟨hd,rfl,Whir4Ext.Transcript.digestBytes_append_inj rest⟩

theorem seed_size (b : Bool) (c d : Digest) (w : ByteArray) (hw : w.size = 59) :
    (digestBytes d ++ seed b c w).size = 159 := by
  have sz (x : Digest) : (digestBytes x).size = 32 := x.size_toArray
  cases b <;> simp only [seed, ByteArray.size_append, sz, hw] <;> decide

theorem bindEnds_size (q : ByteArray) (a b : Array Nat) :
    (bindEnds q a b).size = q.size + 65 := by
  have n (v : Nat) : (Trial.bytes 32 v).size = 32 := by simp [Trial.bytes,ByteArray.size]
  simp only [bindEnds,ByteArray.size_append,n,show (ByteArray.mk #[0]).size = 1 from rfl]

theorem boundSeed_query (b : Bool) (c d : Digest) (w : ByteArray) (a z : Array Nat) :
    digestBytes d ++ boundSeed b c w a z = bindEnds (digestBytes d ++ seed b c w) a z := by
  simp only [boundSeed,bindEnds,ByteArray.append_assoc]

theorem boundSeed_size (b : Bool) (c d : Digest) (w : ByteArray) (hw : w.size = 59)
    (a z : Array Nat) : (digestBytes d ++ boundSeed b c w a z).size = 224 := by
  rw [boundSeed_query,bindEnds_size,seed_size b c d w hw]

theorem boundSeed_injective {b b' : Bool} {c c' d d' : Digest} {w w' : ByteArray}
    {a z a' z' : Array Nat}
    (h : digestBytes d ++ boundSeed b c w a z = digestBytes d' ++ boundSeed b' c' w' a' z') :
    d = d' ∧ b = b' ∧ c = c' ∧ w = w' := by
  rw [boundSeed_query,boundSeed_query] at h
  have size := congrArg ByteArray.size h
  rw [bindEnds_size,bindEnds_size] at size
  apply seed_injective
  have key {x y : ByteArray} (eq : bindEnds x a z = bindEnds y a' z')
      (sz : x.size = y.size) : x = y := by
    simp only [bindEnds,ByteArray.append_assoc] at eq
    exact ByteArray.append_inj_left eq sz
  exact key h (Nat.add_right_cancel size)

theorem budget_log (p : OProg Bool) (n : Nat) (L : Log)
    (ok : (budget n p).runLog L = some true) : p.runLog L = some true := by
  induction n generalizing p with
  | zero => cases p <;> simp [budget,OProg.runLog] at ok ⊢; assumption
  | succ n ih =>
    cases p with
    | ret => exact ok
    | query q f =>
      simp only [budget,OProg.runLog] at ok ⊢
      cases he : L.find? (fun e => decide (e.1 = q)) <;> simp [he] at ok ⊢
      exact ih _ ok

end Trial.Entry
