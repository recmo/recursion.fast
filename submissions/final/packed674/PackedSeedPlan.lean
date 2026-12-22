import PackedSeedLayer

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

variable (u : Assignment keys) (i : Fin (maskLimit u))
def seedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : ¬ MarkedFamily (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      seedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip

variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Reader d pi L}

attribute [local irreducible] seedTest BEEP.seedWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r.cutoff = j.val+1)
    (hm : ¬ MarkedFamily (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = seedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.seedWindow (coordinates u k)
        (lanesWord (Charts.rows (coordinates u k) (rawRow k r (Wire.seedRoot c)) R.val))
        (BEEP.floor k 0)) := by
  refine seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,seedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]

end
end Packed674.Machine
