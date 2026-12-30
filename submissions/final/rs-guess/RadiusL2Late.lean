import RadiusL2Stars

namespace RadiusL2
open Finset RadiusHistory RadiusHistory.Deletion RadiusCollect
open scoped Classical
noncomputable section

def latePrice (_ : ℕ) : Price := ⟨0,0,0,1⟩
def lateCap : Cap := ⟨0,0,0,1,le_rfl,le_rfl,le_rfl,zero_le_one⟩

theorem late_loss {ι : Type} [Fintype ι] {xs ys : History ι} (e : Erases xs ys) :
    earned latePrice 101 xs - earned latePrice 101 ys ≤ extra 0 xs - extra 0 ys := by
  have h := e.cost (c:=lateCap) (p:=latePrice) 101 (by
    intro i _
    norm_num [lateCap,Cap.covers,latePrice])
  simpa [Cap.rate,lateCap] using h

namespace Selection
variable {α ι : Type} [Fintype ι] {s : α → Finset ι}

theorem late_step (xs : List α) (a : α) :
    earned latePrice 101 ((a::xs).map s) =
      earned latePrice 101 (xs.map s) + 590*min (fraction (s:=s) a xs) ratio := by
  have h : Deletion.hits 2 (xs.map s) (s a) = 590*fraction (s:=s) a xs := by
    unfold Deletion.hits fraction
    rw [mul_div_cancel₀ _ (by norm_num : (590:ℝ) ≠ 0)]
    simp [late]
    congr 1
    ext
    simp
  rw [List.map_cons,earned,h,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 590)]
  norm_num [latePrice,Price.pay,ratio,min_comm]

variable [Fintype α] (P : Selection s target)

theorem late_mean (n : ℕ) :
    iid P.weights n (fun xs => earned latePrice 101 (xs.map s)) =
      590 * ∑ i ∈ range n, P.labels (fun a =>
        iid P.weights i (fun xs => min (fraction (s:=s) a xs) ratio)) := by
  induction n with
  | zero => simp [iid,earned]
  | succ n ih =>
    let g := fun a => iid P.weights n (fun xs => min (fraction (s:=s) a xs) ratio)
    have step (a : α) :
        iid P.weights n (fun xs => earned latePrice 101 ((a::xs).map s)) =
        590*g a + iid P.weights n (fun xs => earned latePrice 101 (xs.map s)) := by
      simp only [late_step,iid_add]
      have h := iid_affine P.weights_mass n (fun xs => min (fraction (s:=s) a xs) ratio) 590 0
      simp only [add_zero] at h
      rw [h,add_comm]
    rw [iid,sum_range_succ]
    simp_rw [step]
    rw [affine P.weights_mass,P.uniform,ih]
    unfold g
    ring

end Selection
end
end RadiusL2
#print axioms RadiusL2.Selection.late_mean
