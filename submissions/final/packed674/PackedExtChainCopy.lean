import PackedExtChainAnswers
import PackedExtChainHistory
import Lvm6XFillG

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open RowFold (Challenges challenge)
open LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def startAt : Fin 3 → Nat | 0 => 214 | 1 => 267 | 2 => 319
def atPair (k : Fin 3) (j : Nat) := startAt k + delta j

def pairCopies (k : Fin 3) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair k j
  let a := challenge k j
  [(true,ansB+4*p,a),(true,ansB+4*p+1,a+1),
   (true,ansB+4*(p+1),a+2),(true,ansB+4*(p+1)+1,a+2+1)]

def copies := [0,1,2].flatMap fun k : Fin 3 => (List.range 4).flatMap (pairCopies k)

def Outside (z : Nat) := ∀ k : Fin 3, z < challenge k 0 ∨ challenge k 0+16 ≤ z

theorem copies_static : copies.length = 48 ∧ copies.all (cpOK (challenge 0 0) XB.mem6B) ∧
    (copies.map fun e => e.2.2).Nodup := by decide +kernel

theorem copies_member (k : Fin 3) (j : Nat) (hj : j < 4) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies k j) : e ∈ copies := by
  have hk : k ∈ ([0,1,2] : List (Fin 3)) := by fin_cases k <;> decide
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩⟩

theorem outside_copy {z : Nat} (h : Outside z) : z ∉ copies.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [challenge] at h <;> omega

theorem low_word (d : Digest) (i : Fin 4) :
    (packBytes d.toList).getD i.val 0 =
      (Layer.little ⟨d.toArray⟩ (8*i.val) 8).toUInt64.toBitVec := by
  let b := ByteArray.mk d.toArray
  have hb : 8*i.val + 8 ≤ b.size := by
    have sz : b.size = 32 := d.size_toArray
    omega
  rw [cr_pk_getD',Layer.row_le _ _ hb,DomainLog.le8 _ _ hb]
  rfl

theorem digest_field {M : Mem} {a : Nat} {d : Digest}
    (h0 : rd M a = (packBytes d.toList).getD 0 0)
    (h1 : rd M (a+1) = (packBytes d.toList).getD 1 0) :
    Lvm6.X.rdE2 M a = Wire.fieldOf d := by
  have lo : rd M a = (Layer.little ⟨d.toArray⟩ 0 8).toUInt64.toBitVec :=
    h0.trans (low_word d 0)
  have hi : rd M (a+1) = (Layer.little ⟨d.toArray⟩ 8 8).toUInt64.toBitVec :=
    h1.trans (low_word d 1)
  unfold Lvm6.X.rdE2 Lvm.X.rdK
  rw [lo,hi]
  rfl

variable {L : Log} {v : Proof} {s : St} {I : Array Word}

theorem copied_level {k : Fin 3} {cs : Array (FE2 × FE2)}
    (answers : Answers L v s.M) (h : Captured L v (startAt k) cs)
    (put : ∀ e ∈ copies, rd (semXIR I (cpsIR copies) s).M e.2.2 = cpV I s.M e) :
    Challenges k cs (semXIR I (cpsIR copies) s).M := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 ⟨j,hj⟩
  let p := atPair k j
  have bound : p+1 < 336 := by
    have d : delta j ≤ 15 := by unfold delta; split <;> decide
    have top : startAt k ≤ 319 := by fin_cases k <;> decide
    unfold p atPair; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p+1) bound b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies k j) := put e (copies_member k j hj e he)
  have x := each (true,ansB+4*p,challenge k j) (by simp [pairCopies,p])
  have y := each (true,ansB+4*p+1,challenge k j+1) (by simp [pairCopies,p])
  have z := each (true,ansB+4*(p+1),challenge k j+2) (by simp [pairCopies,p])
  have w := each (true,ansB+4*(p+1)+1,challenge k j+2+1) (by simp [pairCopies,p])
  simp only [cpV,ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩

theorem copied (I : Array Word) {π : Proof} {e : BEEP.Execution}
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) (ans : Answers L v s.M)
    (h : HistoryAt L v π e) :
    let t := semXIR I (cpsIR copies) s
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    ∀ z, regs ≤ z → Outside z → rd t.M z = rd s.M z := by
  obtain ⟨put,fr,_⟩ := cpsIR_sem I _ _ copies s hs hz copies_static.2.1 copies_static.2.2
  exact ⟨copied_level (k := 0) ans h.cs₀ put,copied_level (k := 1) ans h.cs₁ put,
    copied_level (k := 2) ans h.cs₂ put,fun z hr ho => fr z hr (outside_copy ho)⟩

end Packed674.Machine.Chain
