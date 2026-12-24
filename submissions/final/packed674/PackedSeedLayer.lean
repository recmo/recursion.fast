import PackedSeedTest
import PackedIndexKeys

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000

def RootIn (pre : Log) (root : Digest) (k : Fin 3) : Prop :=
  ∃ x y, ((tree k).pair 1 x y,root) ∈ pre

def rootLayer (pre : Log) (root : Digest) : Fin 3 :=
  if h : ∃ k, RootIn pre root k then h.choose else 0

theorem RootIn.classify {pre : Log} {root : Digest} {k : Fin 3}
    (h : RootIn pre root k) (clean : ¬FullBad pre) : rootLayer pre root = k := by
  have ex : ∃ j, RootIn pre root j := ⟨k,h⟩
  rw [rootLayer,dite_eq_left ex]
  obtain ⟨x,y,h₁⟩ := ex.choose_spec
  obtain ⟨a,b,h₂⟩ := h
  have nd : (pre.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have eq := congrArg (fun z : ByteArray × Digest => mchgHdr5Parts z.1)
    (List.inj_on_of_nodup_map nd h₁ h₂ rfl)
  have bound (l : Layer) : 1 < 2*l.count := by cases l <;> decide
  simp only [pair,index_parts _ _ (bound _),Option.some.injEq,Prod.mk.injEq] at eq
  have idx : ∀ i : Fin 3, (tree i).idx = i.val := by intro i; fin_cases i <;> rfl
  simp only [idx] at eq
  apply Fin.ext
  omega

def chartAt (u : Assignment keys) (k : Fin 3) (i : Fin (maskLimit u))
    (hr : ¬ Repeats 16 (coordinates u k)) : Finset (Position k) :=
  if h : ∃ R, (mask_slot k hr).some R = i then h.choose.val else ∅

theorem chartAt_slot (u : Assignment keys) (k : Fin 3) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k))) :
    chartAt u k ((mask_slot k hr).some R) hr = R.val := by
  let f := (mask_slot k hr).some
  have ex : ∃ S, f S = f R := ⟨R,rfl⟩
  rw [chartAt,dite_eq_left ex]
  exact congrArg Subtype.val (f.injective ex.choose_spec)

end
end Packed674.Machine
