/- Dyadic weighted AM–GM for shortening. All arguments are natural numbers. -/
namespace RadiusTilt

theorem pair (a b : Nat) : 2^2*(a*b) ≤ (a+b)^2 := by
  have aux (x y : Nat) : 2^2*(x*((x+y))) ≤ (x+(x+y))^2 := by
    have e : (x+(x+y))^2 = 2^2*(x*(x+y))+y^2 := by grind
    rw [e]
    exact Nat.le_add_right _ _
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact aux a d
  · rw [Nat.add_comm a, Nat.mul_comm a]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact aux b d

def Mean (m u v a b : Nat) :=
  m^m * (a^u*b^v) ≤ (u*a+v*b)^m

theorem join {m u v w z a b : Nat}
    (l : Mean m u v a b) (r : Mean m w z a b) :
    Mean (m*2) (u+w) (v+z) a b := by
  unfold Mean at *
  have h := Nat.pow_le_pow_left (pair (u*a+v*b) (w*a+z*b)) m
  rw [Nat.mul_pow, Nat.mul_pow (u*a+v*b), ← Nat.pow_mul, ← Nat.pow_mul] at h
  rw [Nat.add_mul, Nat.add_mul v, Nat.add_add_add_comm,
    Nat.pow_add a, Nat.pow_add b, Nat.mul_pow, Nat.mul_comm m 2,
    Nat.pow_mul m 2, Nat.pow_two, Nat.mul_pow m m]
  apply Nat.le_trans _ h
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul l r))

theorem dyadic (n u v a b : Nat) (sum : u+v = 2^n) : Mean (2^n) u v a b := by
  induction n generalizing u v with
  | zero =>
    have : u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0 := by simp at sum; omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Mean]
  | succ n ih =>
    rw [Nat.pow_succ] at sum ⊢
    let m := 2^n
    let w := min u m
    have h := join (ih w (m-w) (by unfold w m; omega))
      (ih (u-w) (v-(m-w)) (by unfold w m; omega))
    rw [show w+(u-w) = u by unfold w; omega,
        show m-w+(v-(m-w)) = v by unfold w m; omega] at h
    exact h

/-- Use the same common denominator d H for all three odds factors. -/
theorem tilt (n k j t d r : Nat) (hj : j ≤ k) (ht : t ≤ 2^n) :
    let U := 2^n
    let H := k*U-t*j
    (d*H+r*k*U)^(U-t) * (d*H+r*(k-j)*U)^t ≤ ((d+r)*H)^U := by
  intro U H
  have mass : (U-t)*k + t*(k-j) = H := by
    have eq : (U-t)*k + t*(k-j) + t*j = k*U := by
      rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel hj,
        ← Nat.add_mul, Nat.sub_add_cancel ht, Nat.mul_comm]
    unfold H
    omega
  have balance : (U-t)*(d*H+r*k*U) + t*(d*H+r*(k-j)*U) = U*((d+r)*H) := by
    rw [Nat.mul_add, Nat.mul_add t, Nat.add_add_add_comm,
        ← Nat.add_mul, Nat.sub_add_cancel ht]
    calc
      _ = U*(d*H)+U*(r*((U-t)*k+t*(k-j))) := by
        rw [Nat.mul_add r, Nat.mul_add U (r*_)]
        unfold U; ac_rfl
      _ = _ := by rw [mass,Nat.add_mul,Nat.mul_add]
  have h := dyadic n (U-t) t (d*H+r*k*U) (d*H+r*(k-j)*U) (Nat.sub_add_cancel ht)
  unfold Mean at h
  rw [balance,Nat.mul_pow U] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (Nat.two_pow_pos _))

theorem repeat_bound {a b c d e m n : Nat} (hc : 0 < c)
    (block : c*a^m ≤ d*b^m) (count : d^n ≤ e*c^n) :
    a^(m*n) ≤ e*b^(m*n) := by
  have h := Nat.pow_le_pow_left block n
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hc (n := n))
  exact Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _ count)
    (Nat.le_of_eq (by ac_rfl)))

set_option exponentiation.threshold 555 in
/-- A fixed basis extension selects delta sites and skips n others. -/
theorem extension (n delta : Nat) (hn : n ≤ 12582912) :
    32768^(delta+n) ≤ 2^(15*delta+555) * 32767^n := by
  have block : 1103*32768^4096 ≤ 1250*32767^4096 := by decide +kernel
  have count : 1250^3072 ≤ 2^555*1103^3072 := by decide +kernel
  have bound : 32768^12582912 ≤ 2^555*32767^12582912 := by
    have h := repeat_bound (a := 32768) (b := 32767) (d := 1250) (e := 2^555)
      (m := 4096) (n := 3072) (by decide : 0 < 1103) block count
    rw [show 4096*3072 = 12582912 by decide] at h
    exact h
  have sub : 32768^n ≤ 2^555*32767^n := by
    let m := 12582912-n
    have e : 12582912 = n+m := by unfold m; omega
    rw [e,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 32767 ≤ 32768) m))
        bound) (Nat.pow_pos (by decide))
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ sub

end RadiusTilt
