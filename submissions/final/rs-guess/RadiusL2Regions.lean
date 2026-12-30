import RadiusL2Supply

namespace RadiusL2.Numeric
open scoped Classical
noncomputable section

theorem regions {ι F V : Type} [Fintype ι] [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V]
    (small : Segment 2 159503725 0 D 9)
    (wide : Segment 0 2552059616 0 D 134)
    (n : Fintype.card ι = 2752512) (field : Fintype.card F = 2^64) :
    ((failures V ι F).card : ℝ)*2^280 ≤ 326*(Fintype.card (ι → F):ℝ) := by
  have full : Supply (9+134) (fun c N z =>
      ((c = 2 ∧ N = 159503725) ∨ (c = 0 ∧ N = 2552059616)) ∧ z ∈ Set.Ioc (0:ℝ) 1) := by
    apply Supply.add small wide
    rintro c N z ⟨hc,lo,hi⟩
    have left : point 0 ≤ z := by simpa [point] using lo.le
    have right : z ≤ point D := hi.trans_eq (div_self dp.ne').symm
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨by norm_num,by norm_num,left,right⟩
    exact .inr ⟨by norm_num,by norm_num,left,right⟩
  obtain ⟨α,f,T,count,prices,wins⟩ := full
  have cover : Cover T := fun c N z h hz => wins c N z ⟨h,hz⟩
  have e := list_probability V ι F n cover (fun i => (prices i).rare n field)
  rw [count,show 9+134 = (143:ℕ) by decide,Nat.cast_ofNat] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end
end RadiusL2.Numeric
#print axioms RadiusL2.Numeric.regions
