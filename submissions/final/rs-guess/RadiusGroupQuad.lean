import RadiusCollect
import RadiusChoice
import RadiusAlgebra

namespace RadiusCollect
open RadiusChord
noncomputable section

def D : ℕ := RadiusSlotWord.D

/-- Each centered numerator is exact, including the scale of the center. -/
def Quad.encodes (a : Quad) (q : Quadratic) (z : ℝ) :=
  0 < a.den ∧
  (a.c:ℝ) = a.den*(q.c+q.h*z^2) ∧
  (a.b:ℝ) = a.den*(q.b-2*q.h*z) ∧
  (a.h:ℝ) = a.den*q.h

def line (s : Shape) : Quad := ⟨0,s.k,0,s.m⟩

def table (r : Row) (z : ℕ) : Quad :=
  let v : ℤ := r.h*2^40
  ⟨((r.c:ℤ)-6*10^7*2^40)*D^2+v*z^2,
    ((r.b:ℤ)*2^20*D-2*v*z)*D,v*D^2,10^7*2^40*D^2⟩

def moment (s : Shape) (d z : ℕ) : Quad :=
  let v := (1000-(s.eta:ℤ))*s.m^2
  ⟨v*z^2-1000*((s.k:ℤ)*D-d*s.m)^2,
    D*(2000*(d:ℤ)*s.m^2+(2000*(s.k:ℤ)-s.eta*s.m)*s.m*D-2*v*z),
    v*D^2,4000*(d:ℤ)*D*s.m^2⟩

def coefficients (s : Shape) (rows : List Row) (z : ℕ) : ℤ → Quad
  | .ofNat 0 => line s
  | .ofNat (n+1) => moment s (n+1) z
  | .negSucc n => match rows[n]? with
    | some row => table row z
    | none => line s

variable (s : Shape) (rows : List Row) (z : ℕ)

theorem line_ok (hm : 0 < s.m) :
    (line s).encodes ⟨0,s.k/(s.m:ℝ),0⟩ (z/(D:ℝ)) := by
  simp [line,Quad.encodes,hm,mul_div_cancel₀ _ (show (s.m:ℝ) ≠ 0 by positivity)]

theorem table_ok (r : Row) :
    (table r z).encodes (rowPoly r) (z/(D:ℝ)) := by
  norm_num [Quad.encodes,table,rowPoly,D,RadiusSlotWord.D]
  constructor <;> ring_nf; simp

theorem moment_ok (n : ℕ) (hm : 0 < s.m) :
    (moment s (n+1) z).encodes
      (secondPoly (s.k/(s.m:ℝ)) (s.eta/(1000:ℝ)) (((n:ℝ)+1)/10^6)) (z/(D:ℝ)) := by
  refine ⟨by unfold moment D RadiusSlotWord.D; dsimp; positivity,?_⟩
  simp only [moment,secondPoly,D,RadiusSlotWord.D]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem coefficients_ok (shape : ℤ) (hm : 0 < s.m) :
    (coefficients s rows z shape).encodes
      (choosePoly rows (s.k/(s.m:ℝ)) (s.eta/(1000:ℝ)) shape) (z/(D:ℝ)) := by
  cases shape with
  | ofNat n =>
    cases n with
    | zero => exact line_ok s z hm
    | succ n => exact moment_ok s z n hm
  | negSucc n =>
    simp only [coefficients,choosePoly]
    cases rows[n]? with
    | none => exact line_ok s z hm
    | some r => exact table_ok z r

end
end RadiusCollect
#print axioms RadiusCollect.coefficients_ok
