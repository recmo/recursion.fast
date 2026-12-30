import RadiusAuxWeights
import RadiusAuxTotals

namespace RadiusHistory.AuxDebit.Cell
open Finset RadiusChord
noncomputable section

variable (C : Cell)

theorem low_chord {f : ℝ → ℝ} {d : ℝ} (h : C.err f ≤ d) :
    mix C.θ (f C.l-d) (f C.h-d) ≤ f C.y := by
  unfold err mix at *
  linarith only [h]

theorem high_chord {f : ℝ → ℝ} {d : ℝ} (h : -C.err f ≤ d) :
    f C.y ≤ mix C.θ (f C.l+d) (f C.h+d) := by
  unfold err mix at *
  linarith only [h]

theorem marks_chord (n : ℕ) :
    C.err (marks n) ≤ C.subMarks n ∧ -C.err (marks n) ≤ C.addMarks n := by
  by_cases hn : n=0
  · simp [hn,err,marks,geom,power,subMarks,addMarks,sumPrice,price,pad,mix]
  exact C.prefix_bounds n (by omega)

def chosen (w : ℝ) (n : ℕ) (x : ℝ) :=
  if 0 ≤ w then marks n x - C.subMarks n else marks n x + C.addMarks n

theorem signed_chord (w : ℝ) (n : ℕ) :
    w*mix C.θ (C.chosen w n C.l) (C.chosen w n C.h) ≤ w*marks n C.y := by
  unfold chosen
  split
  · exact mul_le_mul_of_nonneg_left (C.low_chord (C.marks_chord n).1) (by assumption)
  · exact mul_le_mul_of_nonpos_left (C.high_chord (C.marks_chord n).2) (by linarith)

variable {ι : Type} (I : Finset ι) (q : ι → Trial) (a δ e s d : ℝ) (c b : ℕ)

def endpointScore (x : ℝ) :=
  let w := (∑ i ∈ I, (q i).left c)-(∑ i ∈ I, (q i).J)*s
  columns I q a δ e s d c b
    (hit (c-1) x-C.subHit (c-1)) (hit (b-1) x+C.addHit (b-1))
    (C.chosen w (c-1) x) (marks (b-1) x-C.subMarks (b-1))
    (fun t => pairs (t-1) x-C.subPairs (t-1)) (fun t => marks (t-1) x-C.subMarks (t-1))

def actualScore (x : ℝ) :=
  columns I q a δ e s d c b
    (hit (c-1) x) (hit (b-1) x) (marks (c-1) x) (marks (b-1) x)
    (fun t => pairs (t-1) x) (fun t => marks (t-1) x)

theorem interpolate (lt : c < b) (ok : ∀ i ∈ I, (q i).Valid c b) (hs : 0 ≤ s) :
    mix C.θ (C.endpointScore I q a δ e s d c b C.l) (C.endpointScore I q a δ e s d c b C.h)
      ≤ actualScore I q a δ e s d c b C.y := by
  let w := (∑ i ∈ I, (q i).left c)-(∑ i ∈ I, (q i).J)*s
  have le := directed I q a δ e s d c b lt ok hs
    (p := fun t => mix C.θ (pairs (t-1) C.l-C.subPairs (t-1)) (pairs (t-1) C.h-C.subPairs (t-1)))
    (m := fun t => mix C.θ (marks (t-1) C.l-C.subMarks (t-1)) (marks (t-1) C.h-C.subMarks (t-1)))
    (p' := fun t => pairs (t-1) C.y) (m' := fun t => marks (t-1) C.y)
    (C.low_chord (C.tail (c-1)).1) (C.high_chord (C.tail (b-1)).2)
    (C.low_chord (C.marks_chord (b-1)).1) (C.signed_chord w (c-1))
    (fun i _ => C.low_chord (C.pair_bound ((q i).t-1)))
    (fun i _ => C.low_chord (C.marks_chord ((q i).t-1)).1)
  apply le_trans _ le
  have distribute (f g : ι → ℝ) :
      ∑ i ∈ I, mix C.θ (f i) (g i) = mix C.θ (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
    simp only [mix,sum_add_distrib,mul_sum]
  have dot (r v p m P M : ℝ) :
      r*mix C.θ p P + v*mix C.θ m M = mix C.θ (r*p+v*m) (r*P+v*M) := by
    unfold mix
    ring
  simp only [endpointScore,columns,dot,distribute]
  unfold mix w
  exact le_of_eq (by ring)

end
end RadiusHistory.AuxDebit.Cell
#print axioms RadiusHistory.AuxDebit.Cell.interpolate
