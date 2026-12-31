import OpeningTrace76Quota

-- Reprice the release SharedLate counting argument for the public grades.
section ScopeRecoveredLateBad

namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Lvm Lvm6.Balanced Finset Layer LeanVM.Parameters Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def paidLimit (l : Layer) := ticket l

def paid (l : Layer) (d : Digest) := Wire.ticket d < (paidLimit l)

theorem paid_card (l : Layer) : (satisfying (paid l)).card ≤ 2^192 * (paidLimit l) := by
  let enc : ↥(satisfying (paid l)) → (E2 × Fin (paidLimit l)) × LatePoint.Coordinate := fun d =>
    ((Wire.fieldOf d,⟨Wire.ticket d,(mem_satisfying (paid l) d.val).mp d.property⟩),LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact Wire.fields_inj (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin,card_E2] at h
  exact h.trans (by cases l <;> decide)

def passing (l : Layer) := 33*2^51*(paidLimit l) + 4440
abbrev Active := Log → ByteArray → Prop
def always : Active := fun _ _ => True
def counter (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) :=
  boundedCount test (fun _ _ => h) n L

variable {α : Type}

theorem tail (G : OProg α) (test : Active) (h : Digest → Prop) (n a : Nat)
    (step : 33*n*(satisfying h).card ≤ 32*a*2^256) :
    prob (fun _ L => a+4440 < counter test h n L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  refine prob_boundedCount_gt_le test (fun _ _ => h) n a _ ((satisfying h).card / (2 : ℝ≥0)^256)
    (fun _ _ _ => le_rfl) ?_ le_rfl G
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast step

theorem paid_tail (l : Layer) (G : OProg α) :
    prob (fun _ L => passing l < counter always (paid l) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  apply tail
  exact (Nat.mul_le_mul_left _ (paid_card l)).trans (by cases l <;> decide +kernel)

def layers : Finset Layer := {.first,.middle,.last}
theorem layer_mem (l : Layer) : l ∈ layers := by cases l <;> decide

def Bad (L : Log) := ∃ l ∈ layers, passing l < counter always (paid l) logCap L

theorem not_bad_nil : ¬Bad [] := by
  rintro ⟨l,_,h⟩
  simp [counter,boundedCount_nil] at h

theorem bad_mono {L R : Log} (h : Bad L) : Bad (L ++ R) := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,hl,h.trans_le (boundedCount_mono _ _ _)⟩

theorem prob_bad_le (G : OProg α) :
    prob (fun _ L => Bad L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 150 := by
  unfold Bad
  refine (prob_exists_le layers _ G []).trans ?_
  apply (sum_le_sum (fun l _ => paid_tail l G)).trans
  rw [sum_const,nsmul_eq_mul,show layers.card = 3 by decide,← NNReal.coe_le_coe]
  push_cast
  norm_num

end
end Trial.Entry.Opening.Trace.Late

end ScopeRecoveredLateBad

section ScopeRecoveredLatePrice

namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Finset Layer Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def band (l : Layer) :=
  (range (2*(sites l))).filter fun i => 0 < i ∧ i.log2 ≤ (depth l) ∧ width l i < 31

theorem band_mem {l : Layer} {i : Nat} (hi : 0 < i) (top : i < 2*(sites l)) (short : width l i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top,hi,?_,short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show (depth l)+1 ≤ i.log2 by omega)
  have hc : 2*(sites l) ≤ 2^((depth l)+1) := by cases l <;> decide
  omega

-- Charging every passing ground request covers raw queries between continuation
-- answers. Even the shortest label supports this entire pool.
def load (l : Layer) (_ : Nat) := passing l

theorem width_ok (l : Layer) (i : Nat) :
    (4 ≤ width l i ∧ width l i < 23) ∨ width l i = 31 ∨ width l i = 32 := by
  have limits (t : Layer) : ∀ r : Fin (depth t),
      let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
      229 ≤ bits ∧ bits ≤ 248 := by cases t <;> decide +kernel
  unfold width
  split
  · exact .inr (.inr rfl)
  next h =>
    have hr : depth l - i.log2 < depth l := by
      have hd : 0 < depth l := by cases l <;> decide
      omega
    have hc := limits l ⟨_,hr⟩
    dsimp only at hc ⊢
    split
    · exact .inr (.inl rfl)
    · exact .inl (by omega)

theorem load_price {l : Layer} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 295 * 2^(mchgBitWidth (width l i)) := by
  let floor : Layer → Nat := fun t => if t = .first then 229 else 233
  have hw : floor l ≤ mchgBitWidth (width l i) := by
    have bounds (t : Layer) : ∀ r : Fin (depth t),
        let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
        floor t ≤ mchgBitWidth (if bits = 248 then 31 else bits - 225) := by
      cases t <;> decide +kernel
    unfold width
    split
    · cases l <;> decide
    next h =>
      have hr : depth l - i.log2 < depth l := by
        have hd : 0 < depth l := by cases l <;> decide
        omega
      exact bounds l ⟨_,hr⟩
  have h : passing l * 2^139 ≤ 295 * 2^(floor l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 295 (Nat.pow_le_pow_right (by decide) hw))

theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (width l i) a ∈ s).card * 2^139 ≤ 295 * 2^256 := by
  obtain ⟨hw,_,hiw⟩ := BitGrade.limits (width_ok l i)
  have h := card_filter_mem_le (trimMchg (width l i)) s _ (card_trimMchg_any_fiber hw)
  have he : mchgBitWidth (width l i) + mchgDropBits (width l i) = 256 := by
    unfold mchgDropBits
    omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc,←pow_add,he]

theorem fiber_rate {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (width l i) a ∈ s).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound

end
end Trial.Entry.Opening.Trace.Late

end ScopeRecoveredLatePrice
