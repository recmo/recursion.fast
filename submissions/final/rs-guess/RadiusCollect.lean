/- Integer coefficient collection for RadiusCoarse.md. -/
namespace RadiusCollect

structure Quad where
  c : Int
  b : Int
  h : Int
  den : Int

/-- Raw integer parameters. P is the scale of d and z. -/
def centered (P d z c b h k m e : Int) : Quad :=
  if d = 0 then ⟨0,k,0,m⟩
  else if d < 0 then
    ⟨c*P*100000+h*z*z, (b*P-2*h*z)*P, h*P*P, 100000*P*P⟩
  else
    let v := (500-e)*m*m
    ⟨v*z*z-500*(k*P-d*m)^2, P*(1000*d*m*m+(1000*k-e*m)*m*P-2*v*z),
      v*P*P, 2000*d*P*m*m⟩

/-- The numerators encode c, b and h before centering. -/
def raw (P d c b h k m e : Int) : Quad :=
  if d = 0 then ⟨0,k,0,m⟩
  else if d < 0 then ⟨c*100000,b*P,h*P,100000*P⟩
  else
    ⟨-500*(k*P-d*m)^2, P*(1000*d*m*m+(1000*k-e*m)*m*P),
      (500-e)*m*m*P*P, 2000*d*P*m*m⟩

/-- Equality after clearing both denominators. No rounding of the center. -/
theorem center_eq (P d z c b h k m e r T V : Int) :
    let a := raw P d c b h k m e
    let y := centered P d z c b h k m e
    (r*y.c + T*y.b - V*y.h)*a.den*P^2 =
      (r*(a.c*P^2+a.h*z^2) + T*(a.b*P^2-2*a.h*z*P) - V*a.h*P^2)*y.den := by
  simp only [raw,centered]
  split <;> try split
  all_goals simp only <;> grind

/-- Four coefficients, including both debits with their signs. -/
structure Terms where
  fixed : Int
  linear : Int
  spread : Int
  square : Int

def Terms.eval (x : Terms) (D T V R : Int) : Int :=
  x.fixed*D + x.linear*T + x.spread*V + x.square*R

def Terms.roundDown (x : Terms) (q : Int) : Terms :=
  ⟨x.fixed/q,x.linear/q,x.spread/q,x.square/q⟩

def contribution (a : Quad) (s m r price linear den : Int) : Terms :=
  let factor := s*m*price
  (Terms.mk (factor*r*a.c) (s*m*(linear*a.den + price*a.b))
    (-(factor*a.h)) (-(factor*r*a.h))).roundDown (den*a.den)

/-- All four quantities have been scaled by the same denominator D.
    R is the scaled squared corrected residual. -/
theorem contribution_le (a : Quad) (s m r price linear den D T V R : Int)
    (hd : 0 < den*a.den) (hD : 0 ≤ D) (ht : 0 ≤ T) (hv : 0 ≤ V) (hr : 0 ≤ R) :
    (contribution a s m r price linear den).eval D T V R * (den*a.den) ≤
      s*m*(linear*T*a.den + price*(r*a.c*D + T*a.b - a.h*(V + r*R))) := by
  let q := den*a.den
  let x := Terms.mk (s*m*price*r*a.c) (s*m*(linear*a.den + price*a.b))
    (-(s*m*price*a.h)) (-(s*m*price*r*a.h))
  have floor (n : Int) : n/q*q ≤ n := Int.ediv_mul_le n (Int.ne_of_gt hd)
  have hc := Int.mul_le_mul_of_nonneg_right (floor x.fixed) hD
  have hl := Int.mul_le_mul_of_nonneg_right (floor x.linear) ht
  have hs := Int.mul_le_mul_of_nonneg_right (floor x.spread) hv
  have hq := Int.mul_le_mul_of_nonneg_right (floor x.square) hr
  calc
    _ = x.fixed/q*q*D + x.linear/q*q*T + x.spread/q*q*V + x.square/q*q*R := by
      change (x.roundDown q).eval D T V R * q = _
      simp only [Terms.eval, Terms.roundDown]
      grind
    _ ≤ x.eval D T V R := Int.add_le_add (Int.add_le_add (Int.add_le_add hc hl) hs) hq
    _ = _ := by simp only [x,Terms.eval]; grind

end RadiusCollect
