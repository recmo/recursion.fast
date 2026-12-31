import SpeedDispatch

namespace Trial.Speed

-- Physical pair index of one regular lane. Each tile holds 128 pairs.
theorem lane (s l r : Nat) (hs : s < 6) (hl : l < 25) (hr : r < 2560) :
    let i := (25 * s + l) * 2560 + r
    i / 2 / 128 = (25 * s + l) * 10 + r / 256 ∧
    i / 2 % 128 = r % 256 / 2 ∧ i % 2 = r % 2 ∧ i / 2 / 128 < 1500 := by
  dsimp
  omega

-- Column-major compact tiles become row-major entries of the 16-way table.
-- The bottom twelve bits are folded, leaving a 97-entry polynomial.
theorem projection (tile j : Nat) (ht : tile < 12 * 194) (hj : j < 128) :
    let col := tile / 194
    let row := tile % 194 * 128 + j
    let i := 16 * row + col
    col < 12 ∧ row < 24832 ∧ col * 24832 + row = 128 * tile + j ∧
    i % 16 = col ∧ i / 16 % 128 = j ∧ i / 2048 % 2 = tile % 2 ∧
    i / 4096 = tile % 194 / 2 ∧ i / 4096 < 97 := by
  dsimp
  have hc : tile / 194 < 12 := by omega
  have hr : (16 * (tile % 194 * 128 + j) + tile / 194) / 16 = tile % 194 * 128 + j := by omega
  have hb : (16 * (tile % 194 * 128 + j) + tile / 194) / 2048 = tile % 194 := by omega
  have he : tile % 194 % 2 = tile % 2 := Nat.mod_mod_of_dvd tile (by decide : 2 ∣ 194)
  rw [hr, hb, he]
  omega

-- Split out the shared two-bit factors of the ten active tiles.
theorem triple {K : Type} [CommSemiring K] (a b c x y z w : K) (v : Nat → K) :
    a * (x * v 0 + y * v 1 + z * v 2 + w * v 3) +
    b * (x * v 4 + y * v 5 + z * v 6 + w * v 7) +
    c * (x * v 8 + y * v 9) =
    a*x*v 0 + a*y*v 1 + a*z*v 2 + a*w*v 3 +
    b*x*v 4 + b*y*v 5 + b*z*v 6 + b*w*v 7 + c*x*v 8 + c*y*v 9 := by
  simp only [mul_add, ← mul_assoc, ← add_assoc]

end Trial.Speed
