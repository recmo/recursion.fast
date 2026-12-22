import PackedSeedPlan
import PackedBEEPSelection

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

variable {k : Fin 3} (x : Position k → Word) (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))

-- Logical commitment lookup also applies to logs outside the extractor's tape domain.
def rowsBefore (L : Log) (k : Fin 3) (cutoff : Nat) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (L.take cutoff) root j.val).getD .empty

def seedData (k : Fin 3) (pre : Log) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (frozenPrefix pre root) root j.val).getD .empty

def jointSeedTest (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let data := seedData k pre (win q (q.size-40))
  let word := lanesWord (Charts.rows x data R)
  Test.fields (Wire.seedPrice (tree k)) (BEEP.jointWindow x data word (BEEP.floor k 0))
    (BEEP.joint_card x data hm hr word _ (by unfold BEEP.floor; omega))

variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}

attribute [local irreducible] seedData BEEP.jointWindow Charts.rows rowsBefore Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem joint_seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = jointSeedTest x hm hr R pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.jointWindow x (rowsBefore L k r (Wire.seedRoot c)) (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R))
        (BEEP.floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (BEEP.joint_card x (rowsBefore L k r (Wire.seedRoot c)) hm hr (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R)) (BEEP.floor k 0) (by unfold BEEP.floor; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query,s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here,Option.some.injEq] at e
    rw [e,query]
  obtain ⟨a,b,e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length,here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i,by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedData k pre (win s.query (s.query.size-40)) = rowsBefore L k r (Wire.seedRoot c) := by
    rw [query,Wire.seed_suffix c size]
    funext j
    unfold seedData rowsBefore
    rw [cut,frozen_prefix root eq early]
  have sub : L.take pre.length = pre := by rw [eq,List.append_assoc,List.take_left]
  have hearly : ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_take]; omega,by rw [List.getElem_take,e]⟩
  rw [select _ _ eq ⟨a,b,hearly⟩]
  simp only [jointSeedTest,word]

end
end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

variable (u : Assignment keys) (i : Fin (maskLimit u))
def jointSeedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : ¬ MarkedFamily (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      jointSeedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip

variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}

attribute [local irreducible] jointSeedTest BEEP.jointWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_joint_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (hm : ¬ MarkedFamily (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = jointSeedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.jointWindow (coordinates u k) (rowsBefore L k r (Wire.seedRoot c))
        (lanesWord (Charts.rows (coordinates u k) (rowsBefore L k r (Wire.seedRoot c)) R.val))
        (BEEP.floor k 0)) := by
  refine joint_seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,jointSeedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]

end
end Packed674.Machine
