/- A directed binary logarithm. Power inequalities are specifications only. -/
namespace RadiusLog

structure State where
  e : Nat
  z : Nat

def start (a b R : Nat) : State :=
  let e := (a / b).log2
  ⟨e, a * R / (2^e * b)⟩

def step (R : Nat) (s : State) : State :=
  let u := s.z * s.z / R
  if u < 2 * R then ⟨2 * s.e,u⟩ else ⟨2 * s.e + 1,u / 2⟩

def lower (a b R n : Nat) : Nat :=
  (Nat.rec (motive := fun _ => State) (start a b R) (fun _ s => step R s) n).e

def Good (a b R : Nat) (s : State) : Prop :=
  R ≤ s.z ∧ s.z * (2^s.e * b) ≤ a * R

theorem start_good {a b R : Nat} (hb : 0 < b) (ha : b ≤ a) :
    Good a b R (start a b R) := by
  let e := (a/b).log2
  have he : 2^e ≤ a/b := Nat.log2_self_le (by
    have : 1 ≤ a/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
    omega)
  have he' := (Nat.le_div_iff_mul_le hb).mp he
  refine ⟨(Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos e) hb)).mpr ?_,
    Nat.div_mul_le_self _ _⟩
  rw [Nat.mul_comm R]
  exact Nat.mul_le_mul_right R he'

theorem step_good {a b R : Nat} {s : State} (hR : 0 < R)
    (h : Good a b R s) : Good (a^2) (b^2) R (step R s) := by
  have square := Nat.pow_le_pow_left h.2 2
  let u := s.z * s.z / R
  have hu : R ≤ u := (Nat.le_div_iff_mul_le hR).mpr (Nat.mul_le_mul h.1 h.1)
  have bound : u * (2^(2*s.e) * b^2) ≤ a^2 * R := by
    apply Nat.le_of_mul_le_mul_right _ hR
    rw [Nat.mul_comm 2 s.e, Nat.pow_mul]
    calc
      _ = (u * R) * ((2^s.e * b)^2) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (s.z * s.z) * ((2^s.e * b)^2) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ = (s.z * (2^s.e * b))^2 := by rw [Nat.mul_pow s.z, Nat.pow_two s.z]
      _ ≤ (a * R)^2 := square
      _ = _ := by rw [Nat.mul_pow, Nat.pow_two R]; ac_rfl
  simp only [step]
  split
  · exact ⟨hu,bound⟩
  · rename_i hbig
    refine ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr ?_,?_⟩
    · rw [Nat.mul_comm]; exact Nat.le_of_not_gt hbig
    · change u / 2 * (2^(2*s.e+1) * b^2) ≤ _
      rw [Nat.pow_succ]
      calc
        _ = (u/2 * 2) * (2^(2*s.e) * b^2) := by ac_rfl
        _ ≤ _ := Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)) bound

theorem lower_spec {a b R : Nat} (hb : 0 < b) (ha : b ≤ a) (hR : 0 < R) (n : Nat) :
    2^(lower a b R n) * b^(2^n) ≤ a^(2^n) := by
  let run := Nat.rec (motive := fun _ => State) (start a b R) (fun _ s => step R s)
  have inv (i : Nat) : Good (a^(2^i)) (b^(2^i)) R (run i) := by
    induction i with
    | zero => rw [Nat.pow_zero, Nat.pow_one, Nat.pow_one]; exact start_good hb ha
    | succ i ih =>
      rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_mul b]
      exact step_good hR ih
  apply Nat.le_of_mul_le_mul_right _ hR
  rw [Nat.mul_comm _ R]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (inv n).1) (inv n).2

def scale : Nat := 2^80

def entry (t i : Nat) := Nat.mod (Nat.shiftRight t (Nat.mul i 88)) (2^88)

def validEntry (t w i : Nat) :=
  let v := entry t i
  Nat.ble scale v && Nat.ble (Nat.mul w i) (lower v scale scale 24)

def valid (t w n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a => a && validEntry t w i) n

def validTables (t u v : Nat) :=
  valid t 1 256 && valid u 256 256 && valid v 65536 256

def upper (t u v p : Nat) :=
  let x := entry t (Nat.mod p 256)
  let y := entry u (Nat.mod (Nat.div p 256) 256)
  let z := entry v (Nat.mod (Nat.div p 65536) 256)
  Nat.mul (Nat.pow 2 (Nat.div p 16777216)) (Nat.mul (Nat.mul x y) z)

def check (t u v a b p : Nat) :=
  Nat.ble (Nat.mul (upper t u v p) b) (Nat.mul a (scale^3))

theorem valid_at {t w n : Nat} (h : valid t w n = true) (i : Nat) (hi : i < n) :
    validEntry t w i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (valid t w n && validEntry t w n) = true at h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases e : i = n
    · exact e.symm ▸ hr
    · exact ih hl (by omega)

def Bound (D a b p : Nat) : Prop := 2^p*b^D ≤ a^D

theorem entry_bound {t w : Nat} (h : valid t w 256 = true) (i : Nat) :
    Bound (2^24) (entry t (i%256)) scale (w*(i%256)) := by
  have he := valid_at h (i%256) (Nat.mod_lt _ (by decide))
  simp only [validEntry, Bool.and_eq_true,Nat.ble_eq] at he
  have hs : 0 < scale := Nat.two_pow_pos _
  apply Nat.le_trans _ (lower_spec hs he.1 hs 24)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he.2)

theorem Bound.mul {D a b p x y z : Nat} (h : Bound D a b p) (g : Bound D x y z) :
    Bound D (a*x) (b*y) (p+z) := by
  unfold Bound at *
  rw [Nat.pow_add, Nat.mul_pow, Nat.mul_pow]
  calc
    _ = (2^p*b^D)*(2^z*y^D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul h g

theorem Bound.shift {D a b p : Nat} (h : Bound D a b p) (e : Nat) :
    Bound D (2^e*a) b (D*e+p) := by
  unfold Bound at *
  rw [Nat.pow_add, Nat.mul_pow, Nat.mul_comm D e, Nat.pow_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

theorem Bound.weaken {D a b p x y : Nat} (h : Bound D x y p)
    (hy : 0 < y) (le : x*b ≤ a*y) : Bound D a b p := by
  unfold Bound at *
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hy (n := D))
  calc
    _ = (2^p*y^D)*b^D := by ac_rfl
    _ ≤ x^D*b^D := Nat.mul_le_mul_right _ h
    _ ≤ _ := by rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left le _

theorem check_sound {t u v a b p : Nat} (h : validTables t u v = true)
    (hc : check t u v a b p = true) : Bound (2^24) a b p := by
  simp only [validTables,Bool.and_eq_true] at h
  have ht := entry_bound h.1.1 p
  have hu := entry_bound h.1.2 (p/256)
  have hv := entry_bound h.2 (p/65536)
  have full := ((ht.mul hu).mul hv).shift (p/16777216)
  have place : 2^24*(p/16777216) + (1*(p%256) + 256*(p/256%256) +
      65536*(p/65536%256)) = p := by omega
  rw [place] at full
  have s : 0 < scale := Nat.two_pow_pos _
  apply full.weaken (Nat.mul_pos (Nat.mul_pos s s) s)
  rw [← Nat.pow_two, ← Nat.pow_succ]
  exact Nat.ble_eq.mp hc

end RadiusLog
