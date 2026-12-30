import RadiusAuxOffsets

namespace RadiusHistory.AuxDebit.Floor

/-- All five ceilings take the positive part of their numerator.
Group additions before each truncated subtraction. -/
def natural (l h n : Nat) : Offsets :=
  if n = 0 then ⟨0,0,0,0,0⟩ else
  let d := h-l
  let p := curr M l n
  let q := curr M h n
  let P := upper M p n
  let Q := upper M q n
  let U := d*(n*priorHi l n)+M*Q-M*p
  let V := M*p-(M*Q+d*(n*priorHi h n))
  let R := d*highSum M l n+M*P-(d*(lowSum M h n+n*prev M l n)+M*q)
  let T := d*(lowSum M l n+n*prev M h n)+M*q-(d*highSum M h n+M*P)
  let A := n*d*M
  ⟨ceilDiv (A*P-(A*q+(M+n*l)*V)) (4*M^2),
   ceilDiv ((M+n*h)*U+A*Q-A*p) (4*M^2),
   ceilDiv ((n-1)*U*h-2*T*M) (4*(M*h)),
   ceilDiv (2*R*M-(n-1)*V*l) (4*(M*l)),
   ceilDiv (R*M-n*V*l) (4*(M*l))⟩

open Finset
noncomputable section

theorem upper_nn (C : Cell) {l h n : ℕ} (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (hn : 1 ≤ n) (size : n < 32768) :
    let f := raw l h n
    let d := (h:ℤ)-l
    0 ≤ d*f.A-M*f.p ∧ 0 ≤ d*(f.S-f.a)+M*f.P := by
  have diff : (M:ℝ)*C.delta = (h:ℝ)-l := by
    rw [Cell.delta,mul_sub,cl,ch,x,x,mul_div_cancel₀ _ mp.ne',mul_div_cancel₀ _ mp.ne']
  let f := inputs C cl ch pl lh hm hn size
  have h₁ : 0 ≤ f.U := le_trans
    (mul_nonneg (sq_nonneg _) (C.price_nn (C.order.trans C.right) n)) (f.prices mp hn).1
  have h₂ : 0 ≤ f.R := le_trans
    (mul_nonneg (mul_nonneg (sq_nonneg _) C.left)
      (sum_nonneg fun i _ => C.price_nn (C.order.trans C.right) i)) (f.prices mp hn).2.2.1
  simp only [Cell.Inputs.U,Cell.Inputs.R,f,inputs,diff] at h₁ h₂
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

private theorem clamp (a b : ℕ) :
    (↑(a-b:ℕ):ℤ) = max 0 ((a:ℤ)-b) := by omega

private theorem trunc (a b : ℕ) (z : ℤ)
    (eq : (a:ℤ)-b = z) : a-b = z.toNat := by omega

theorem natural_eq (C : Cell) {l h n : ℕ} (cl : C.l = x l) (ch : C.h = x h)
    (pl : 0 < l) (lh : l ≤ h) (hm : h ≤ M) (size : n < 32768) :
    natural l h n = offsets l h n := by
  by_cases hn : n=0
  · simp [hn,natural,offsets]
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hu,hr⟩ := upper_nn C cl ch pl lh hm hn1 size
  let d := h-l
  let p := curr M l n
  let q := curr M h n
  let P := upper M p n
  let Q := upper M q n
  let f := raw l h n
  have U : (↑(d*(n*priorHi l n)+M*Q-M*p:ℕ):ℤ) = ((h:ℤ)-l)*f.A-M*f.p := by
    rw [clamp,← max_eq_right hu]
    simp only [d,p,Q,q,raw,Nat.cast_sub lh,Nat.cast_add,Nat.cast_mul]
    ring_nf
  have V : (↑(M*p-(M*Q+d*(n*priorHi h n)):ℕ):ℤ) =
      max 0 (M*f.p-((h:ℤ)-l)*f.B) := by
    rw [clamp]
    simp only [d,p,Q,q,f,raw,Nat.cast_sub lh,Nat.cast_add,Nat.cast_mul]
    ring_nf
  have R : (↑(d*highSum M l n+M*P-(d*(lowSum M h n+n*prev M l n)+M*q):ℕ):ℤ) =
      ((h:ℤ)-l)*(f.S-f.a)+M*f.P := by
    rw [clamp,← max_eq_right hr]
    simp only [d,p,P,q,raw,Nat.cast_sub lh,Nat.cast_add,Nat.cast_mul]
    ring_nf
  have T : (↑(d*(lowSum M l n+n*prev M h n)+M*q-(d*highSum M h n+M*P):ℕ):ℤ) =
      max 0 (((h:ℤ)-l)*(f.s+f.b)-M*f.P) := by
    rw [clamp]
    simp only [d,p,P,q,f,raw,Nat.cast_sub lh,Nat.cast_add,Nat.cast_mul]
    ring_nf
  simp only [natural,offsets,ite_eq_right hn,ceilPos,Offsets.mk.injEq]
  dsimp only [d,p,P,q,Q] at U V R T
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    (apply congrArg (fun a => ceilDiv a _)
     apply trunc
     simp only [U,V,R,T,Nat.cast_sub lh,Nat.cast_sub hn1,Nat.cast_mul,Nat.cast_add,
       Nat.cast_one,Nat.cast_ofNat,f,raw]) <;> ring

end
end RadiusHistory.AuxDebit.Floor
#print axioms RadiusHistory.AuxDebit.Floor.natural_eq
