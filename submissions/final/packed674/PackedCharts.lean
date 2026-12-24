import PackedFoldRow
import PackedRestore

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

namespace Charts
variable {n m : Nat} (x : Fin n → Word)

def coords := (univ.image x).equivFin

def domain : Fin (univ.image x).card ↪ E2 :=
  (coords x).symm.toEmbedding.trans (Function.Embedding.subtype _ |>.trans embed)

-- Only the later occurrences can override the default representative.
theorem exists_row (w : ↥(univ.image x)) :
    (univ.filter fun i => x i = w.val).Nonempty := by
  obtain ⟨i,hi,e⟩ := mem_image.mp w.property
  exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩

def chooseRow (R : Finset (Fin n)) (w : ↥(univ.image x)) : Fin n :=
  if h : ∃ j ∈ R, x j = w.val then h.choose
  else (univ.filter fun i => x i = w.val).min' (exists_row x w)

def rows (data : Fin n → ByteArray) (R : Finset (Fin n)) (i : Fin (univ.image x).card) :=
  data (chooseRow x R ((coords x).symm i))

def choices := (redundant x).powerset

theorem bound (hr : ¬ Repeats 16 x) : (choices x).card ≤ 2^15 := by
  rw [choices,card_powerset]
  exact Nat.pow_le_pow_right (by decide) (redundant_bound x hr)

theorem selected (data : Fin n → ByteArray) (pos : Fin m → Fin n)
    (inj : Function.Injective (fun j => x (pos j))) :
    ∃ R ∈ choices x, ∀ j, ∃ i, domain x i = embed (x (pos j)) ∧
        rows x data R i = data (pos j) := by
  let R := univ.image pos ∩ redundant x
  refine ⟨R,mem_powerset.mpr inter_subset_right,fun j => ?_⟩
  let w : ↥(univ.image x) := ⟨x (pos j),mem_image_of_mem x (mem_univ _)⟩
  refine ⟨coords x w,?_,?_⟩
  · change embed ((coords x).symm (coords x w)).val = _
    rw [Equiv.symm_apply_apply]
  rw [rows,Equiv.symm_apply_apply]
  apply congrArg data
  unfold chooseRow
  split
  next h =>
    obtain ⟨l,_,hl⟩ := mem_image.mp (mem_inter.mp h.choose_spec.1).1
    have eq : x (pos l) = x (pos j) := (congrArg x hl).trans h.choose_spec.2
    exact hl.symm.trans (congrArg pos (inj eq))
  next h =>
    have hj : pos j ∉ redundant x := fun hm =>
      h ⟨pos j,mem_inter.mpr ⟨mem_image_of_mem pos (mem_univ _),hm⟩,rfl⟩
    let F := univ.filter fun i => x i = w.val
    have le := F.min'_le (pos j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    exact le.eq_or_lt.resolve_right fun lt => hj (by unfold redundant; simp only [mem_filter]; exact
      ⟨mem_univ _,_,lt,(mem_filter.mp (F.min'_mem (exists_row x w))).2.symm⟩)
end Charts
end
end Packed674.Machine
