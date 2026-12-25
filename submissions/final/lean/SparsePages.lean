import Init

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace SparsePages

def packed (p : Nat) : Nat :=
  if p < 94 then p else
  if p < 96 then p + 98 else
  if p < 169 then p else
  if p < 170 then 194 else
  if p < 181 then p - 1 else
  if p < 232 then p + 14 else
  if p < 241 then p - 52 else
  if p < 248 then p + 5 else
  if p < 251 then p - 59 else
  if p < 254 then p + 2 else p - 160

def unpacked (p : Nat) : Nat :=
  if p < 94 then p else
  if p < 96 then p + 160 else
  if p < 169 then p else
  if p < 180 then p + 1 else
  if p < 189 then p + 52 else
  if p < 192 then p + 59 else
  if p < 194 then p - 98 else
  if p < 195 then 169 else
  if p < 246 then p - 14 else
  if p < 253 then p - 5 else p - 2

def move (m : Nat → Nat) (stride i : Nat) := m (i / stride) * stride + i % stride

/-- Move the twelve live pages above the private cells into the gap. -/
def rank (i : Nat) :=
  let p := packed i
  if p < 157 then p else if p < 180 then p + 12 else if p < 192 then p - 23 else p

def unrank (p : Nat) :=
  unpacked (if p < 157 then p else if p < 169 then p + 23 else if p < 192 then p - 12 else p)

def dst (i : Nat) :=
  let p := rank i
  p % 4 + p / 16 * 4 + p / 4 % 4 * 64

def src (d : Nat) := unrank (d % 4 + d / 64 * 4 + d / 4 % 16 * 16)

theorem pages : ∀ i : Fin 256,
    dst i.val < 256 ∧ src i.val < 256 ∧
    src (dst i.val) = i.val ∧ dst (src i.val) = i.val ∧
    (dst i.val % 64 ≥ 44 ↔ rank i.val ≥ 176) ∧
    (rank i.val < 169 ↔ packed i.val < 157 ∨ 180 ≤ packed i.val ∧ packed i.val < 192) := by
  decide +kernel

/-- Paired 32-bit limbs and complete 64-bit words use the same permutation. -/
theorem restore (s i : Nat) (hs : 0 < s) (hi : i < 256 * s) :
    move src s (move dst s i) = i := by
  have hp := (pages ⟨i / s, (Nat.div_lt_iff_lt_mul hs).mpr hi⟩).2.2.1
  change src (dst (i / s)) = i / s at hp
  unfold move
  rw [Nat.mul_comm (dst (i / s)) s, Nat.mul_add_div hs, Nat.div_eq_of_lt (Nat.mod_lt i hs), Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_mod, hp, Nat.div_add_mod']

/-- The extractor reads the signed child from logical pages 232 through 247. -/
theorem child (p j : Nat) (hp : p < 16) (hj : j < 4096) :
    move dst 4096 (29*32768 + 4096*p + j) = 4096*dst (232+p) + j ∧
    move src 4096 (4096*dst (232+p) + j) = 29*32768 + 4096*p + j := by
  have h : move dst 4096 (29*32768 + 4096*p + j) = 4096*dst (232+p) + j := by
    unfold move
    rw [show (29*32768 + 4096*p + j)/4096 = 232+p by omega,
      show (29*32768 + 4096*p + j)%4096 = j by omega,Nat.mul_comm]
  exact ⟨h,by rw [← h,restore _ _ (by decide) (by omega)]⟩

/-- The final five columns are zero for any stack supported on the live pages. -/
theorem trailing {α : Type} [Zero α] (q : Nat → α)
    (support : ∀ n, 169 ≤ rank (n / 8192) → q n = 0)
    (i j : Nat) (hi : i < 524288) (hj : j < 4) (last : i % 16 ≥ 11) :
    q (move src 8192 (4 * (i % 64 * 8192 + i / 64) + j)) = 0 := by
  let k := 4 * (i % 64 * 8192 + i / 64) + j
  have hp : k / 8192 < 256 := by unfold k; omega
  have h := pages ⟨k / 8192, hp⟩
  have hb : src (k / 8192) < 256 := h.2.1
  have he : dst (src (k / 8192)) = k / 8192 := h.2.2.2.1
  apply support
  change 169 ≤ rank (move src 8192 k / 8192)
  rw [show move src 8192 k / 8192 = src (k / 8192) by unfold move; omega]
  apply Nat.le_trans (by decide : 169 ≤ 176)
  apply (pages ⟨src (k / 8192), hb⟩).2.2.2.2.1.mp
  change dst (src (k / 8192)) % 64 ≥ 44
  rw [he]
  have hex : k / 8192 = 4 * (i % 64) + (4 * (i / 64) + j) / 8192 := by
    unfold k
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
      Nat.mul_comm (4 * (i % 64)) 8192, Nat.mul_add_div (by decide : 0 < 8192)]
  have heq : i % 64 = 16 * (i % 64 / 16) + i % 16 := by
    have hh := Nat.div_add_mod (i % 64) 16
    rw [Nat.mod_mod_of_dvd i (by decide : 16 ∣ 64)] at hh
    exact hh.symm
  rw [hex, heq, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.mul_add_mod]
  have hsmall : 4 * (i % 16) + (4 * (i / 64) + j) / 8192 < 64 := by omega
  rw [Nat.mod_eq_of_lt hsmall]
  omega

end SparsePages
