import PackedColumns
import PackedRow
import ResourceCheck

namespace Packed674.Recovery
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

def extension {m : Nat} (dom : Fin m ↪ K) : Fin m ↪ E2 where
  toFun i := algebraMap K E2 (dom i)
  inj' := fun _ _ he => dom.injective ((algebraMap K E2).injective he)

def values {m : Nat} (rows : Fin m → ByteArray) (a : Fin 16) (i : Fin m) :=
  FE2.toE2 (readE (rows i) (16*a.val))

def slot (k : Nat) : Fin 16 := ⟨k/2%16,Nat.mod_lt _ (by decide)⟩

theorem limb (l : Fin 3) (row : ByteArray) (k : Nat) (hk : k < 32) :
    wK (Layer.little row (8*k) 8).toUInt64.toBitVec =
      Samples.project l k (FE2.toE2 (readE row (16*(slot k).val))) := by
  have he : (slot k).val = k/2 := Nat.mod_eq_of_lt (by omega)
  rw [he]
  by_cases h : k%2 = 0
  · rw [show 8*k = 16*(k/2) by omega]
    simp only [Samples.project, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ite_true]
    rfl
  · rw [show 8*k = 16*(k/2)+8 by omega]
    simp only [Samples.project, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ite_false]
    rfl

noncomputable def component (l : Fin 3) (P : Fin 16 → E2[X]) (k : Nat) :=
  Solver.component (Samples.project l k) (P (slot k))

-- The two limbs of each extension element are contiguous. The premise
-- counts errors in whole packed rows, with one shared set across lanes.
theorem coefficients (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (dom : Fin (quota l) ↪ K) (rows : Fin (quota l) → ByteArray)
    (hx : ∀ i, dom i = rdK s.M (Rows.coords + i.val))
    (hy : ∀ k < 32, ∀ i : Fin (quota l),
      rd s.M (Samples.start l i.val+k) = (Layer.little (rows i) (8*k) 8).toUInt64.toBitVec)
    (P : Fin 16 → E2[X]) (ht : DegLE (degree l) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR I (Decoder.columns l) s
    Inv t.M ∧ (∀ k < 32, ∀ j ≤ degree l,
      rdK t.M (Decoder.destination l k+j) = Samples.project l k ((P (slot k)).coeff j)) ∧
    ∀ z, Decoder.Preserved l 32 z → rd t.M z = rd s.M z := by
  have batch : Decoder.Inputs l s.M (component l P) := by
    refine ⟨dom,hx,?_⟩
    intro k hk
    refine ⟨(Solver.component_deg _ _).trans (ht _),le_trans (card_le_card ?_) miss⟩
    intro i hi
    obtain ⟨hmem,ne⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hmem,fun hag => ne ?_⟩
    have hval := (mem_agree _ _ _ _).mp hag (slot k)
    change (P (slot k)).eval (algebraMap K E2 (dom i)) = values rows (slot k) i at hval
    refine (Solver.component_eval (algebraMap K E2) _ (Samples.project_linear l k) _ _).trans ?_
    refine (congrArg (Samples.project l k) hval).trans ?_
    change Samples.project l k (values rows (slot k) i) = wK (rd s.M (Samples.start l i.val+k))
    exact (limb l (rows i) k hk).symm.trans (congrArg wK (hy k hk i).symm)
  obtain ⟨hi,out,keep⟩ := Decoder.columns_sem I s hs hz (component l P) batch
  refine ⟨hi,?_,keep⟩
  intro k hk j hj
  rw [out k hk hk j hj,component,Solver.component_coeff]

theorem scan_and_decode_budget (t : Nat) :
    let d := Decoder.columns
    let r := DomainLog.scan
    sizeIR (r 0) + sizeIR (r 1) + sizeIR (r 2) +
      (sizeIR (d 0) + sizeIR (d 1) + sizeIR (d 2)) ≤ 38874 ∧
    cost (r 0) t + cost (r 1) t + cost (r 2) t +
      (cost (d 0) t + cost (d 1) t + cost (d 2) t) ≤ 8424864461383 + 91*t := by
  obtain ⟨a,b⟩ := scans t
  obtain ⟨c,d⟩ := Decoder.columns_budget t
  dsimp only
  constructor <;> omega
end Packed674.Recovery
