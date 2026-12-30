import RadiusGroupTelescope
import RadiusGroupFields

namespace RadiusCollect.Telescope
open RadiusHistory.TiltFloor RadiusBinaryBlocks
noncomputable section

/-- Scaled miss and total mass at predecessor count i+1, denominator Y^(i+1). -/
def miss (x i : ℕ) := (Y-x)^i*(Y-x)
def mass (x i : ℕ) := (Y-x)^i*(Y+i*x)

theorem boundary {x : ℕ} (hx : x ≤ Y) (i : ℕ) :
    (miss x i:ℝ) = (term (coord x) (i+1)).miss * (Y:ℝ)^(i+1) ∧
    (mass x i:ℝ) = (term (coord x) (i+1)).mass * (Y:ℝ)^(i+1) := by
  have pos : (0:ℝ) < Y := by norm_num [Y]
  have sub : 1-coord x = ((Y:ℝ)-x)/Y := by
    unfold coord RadiusHistory.TiltFloor.coord
    field_simp
  simp only [miss,mass,term,Pair.mass,Nat.add_sub_cancel]
  rw [sub]
  simp only [coord,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hx,Nat.cast_add,Nat.cast_one,pow_succ,
    div_pow,RadiusHistory.TiltFloor.coord]
  constructor <;> field_simp
  ring

def A (x a r : ℕ) : ℤ := (miss x a:ℤ)*Y^r - miss x (a+r)
def B (x a r : ℕ) : ℤ := A x a r + (mass x a:ℤ)*Y^r - mass x (a+r)
def C (x a r : ℕ) : ℤ :=
  (Y:ℤ)*A x a r + ((Y:ℤ)-x)*mass x a*Y^r -
    ((Y:ℤ)+((r:ℤ)-1)*x)*mass x (a+r)

theorem exact_sums {x : ℕ} (hx : x ≤ Y) (a r : ℕ) :
    let y := coord x
    let d := (Y:ℝ)^(a+r+1)
    (A x a r:ℝ) = y*(interval y a r).miss*d ∧
    (B x a r:ℝ) = y*(interval y a r).mass*d ∧
    (C x a r:ℝ) = Y*y^2*index (a+1) r y*d := by
  have xeq : (x:ℝ) = Y * coord x := by
    have pos : (0:ℝ) < Y := by norm_num [Y]
    unfold coord RadiusHistory.TiltFloor.coord
    field_simp
  have ml := (boundary hx a).1
  have bl := (boundary hx a).2
  obtain ⟨mr,br⟩ := boundary hx (a+r)
  obtain ⟨ha,hb,_⟩ := intervals (coord x) a r
  have hc := weighted (coord x) a r
  have join : (Y:ℝ)^(a+r+1) = (Y:ℝ)^(a+1)*Y^r := by
    rw [← pow_add,show a+1+r = a+r+1 by omega]
  rw [show a+1+r = a+r+1 by omega] at ha hb hc
  dsimp only
  simp only [C,B,A,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_pow,
    Int.cast_natCast,Int.cast_one,ml,bl,mr,br,ha,hb,join]
  refine ⟨by ring,by ring,?_⟩
  rw [mul_assoc (Y:ℝ) ((coord x)^2),hc,xeq]
  ring

end
end RadiusCollect.Telescope
#print axioms RadiusCollect.Telescope.exact_sums
