import RadiusIndicator

namespace RadiusChord
open RadiusHistory Finset
noncomputable section

structure Quadratic where
  c : ℝ
  b : ℝ
  h : ℝ

def Quadratic.eval (p : Quadratic) (x : ℝ) := Q p.c p.b p.h x

def rowPoly (q : Row) : Quadratic :=
  ⟨q.c / (10^7*2^40) - 6, q.b / (10^7*2^20), q.h / 10^7⟩

theorem row_eval (q : Row) (x : ℝ) : (rowPoly q).eval x = decode q x := by
  unfold rowPoly Quadratic.eval decode Q
  dsimp only
  ring

def secondPoly (a η d : ℝ) : Quadratic :=
  ⟨a/2 - d/4 - a^2/(4*d), 1/2+(2*a-η)/(4*d), (1-η)/(4*d)⟩

theorem second_le {a η d S M : ℝ} {D : ℕ} (e : Envelope a η D S M)
    (hd : 0 < d) (hs : 0 ≤ S) (hu : S ≤ 1) (he : 0 ≤ η) :
    (secondPoly a η d).eval S ≤ M := by
  let T := (S-a)^2+η*S*(1-S)
  have hn : 0 ≤ T := add_nonneg (sq_nonneg _)
    (mul_nonneg (mul_nonneg he hs) (sub_nonneg.mpr hu))
  have g : gap a S ((secondPoly a η d).eval S) = (d^2+T)/(2*d) := by
    unfold gap secondPoly Quadratic.eval Q T
    dsimp only
    field_simp
    ring
  apply e.second
  · rw [g]
    positivity
  · rw [g]
    change T ≤ _
    rw [div_pow,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (d^2-T)]

/-- Negative shapes use zero-based table indices. The straight chord
also gives a total definition outside the supplied table. -/
def choosePoly (rows : List Row) (a η : ℝ) : ℤ → Quadratic
  | .ofNat 0 => ⟨0,a,0⟩
  | .ofNat (n+1) => secondPoly a η ((n+1:ℝ)/10^6)
  | .negSucc n => match rows[n]? with
    | some q => rowPoly q
    | none => ⟨0,a,0⟩

theorem choose_le {rows : List Row} {a η S M : ℝ}
    (he' : η ≤ 1)
    (line : a*S ≤ M) (second : ∀ d : ℝ, 0 < d → (secondPoly a η d).eval S ≤ M)
    (table : ∀ q ∈ rows, decode q S ≤ M) (shape : ℤ) :
    let q := choosePoly rows a η shape
    0 ≤ q.h ∧ q.eval S ≤ M := by
  have chord : 0 ≤ (⟨0,a,0⟩ : Quadratic).h ∧ (⟨0,a,0⟩ : Quadratic).eval S ≤ M := by
    simpa [Quadratic.eval,Q]
  match shape with
  | .ofNat 0 => exact chord
  | .ofNat (n+1) =>
    exact ⟨div_nonneg (sub_nonneg.mpr he') (by positivity),second _ (by positivity)⟩
  | .negSucc n =>
    simp only [choosePoly]
    split
    · rename_i q h
      rw [row_eval]
      exact ⟨by unfold rowPoly; dsimp; positivity,table q (List.mem_of_getElem? h)⟩
    · exact chord

variable {α ι : Type} [Fintype α] [Fintype ι] (P : Maximum α ι)

theorem chord_le {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) {f : ι → ℝ}
    (bit : ∀ j, f j = 0 ∨ f j = 1) :
    a * avg P.p f ≤ avg P.w (fun u => min (P.fraction f u) a) := by
  rw [← P.site_mean f,← Law.avg_mul]
  apply sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ (P.pos u).le
  have pm : 0 < (P.m:ℝ) := by exact_mod_cast P.hm
  have low : 0 ≤ P.fraction f u := div_nonneg
    (sum_nonneg (fun j _ => by rcases bit j with e|e <;> simp [e])) pm.le
  have high : P.fraction f u ≤ 1 := by
    apply (div_le_one pm).mpr
    calc
      _ ≤ ∑ _ ∈ P.s u, (1:ℝ) := sum_le_sum fun j _ => by
        rcases bit j with e|e <;> simp [e]
      _ = _ := by simp [P.size]
  exact le_min (mul_le_of_le_one_left low hu) (mul_le_of_le_one_right ha high)

def ValidChoice (s : Shape) (rows : List Row) (P : Maximum α ι) :=
  ∀ (f : ι → ℝ), (∀ j, f j = 0 ∨ f j = 1) → ∀ shape : ℤ,
  let q := choosePoly rows ((s.k:ℝ)/s.m) ((s.eta:ℝ)/1000) shape
  0 ≤ q.h ∧ q.eval (avg P.p f) ≤ avg P.w (fun u => min (P.fraction f u) ((s.k:ℝ)/s.m))

theorem all_choices {s : Shape} {rows : List Row} (cert : Certified s rows)
    (global : P.Global) (hd : 0 < s.degree) (limit : s.degree*P.B ≤ P.A)
    (rate : (P.B:ℝ)/P.A = (s.eta:ℝ)/1000)
    (cap : (s.k:ℝ)/s.m ≤ 1) (eta : (s.eta:ℝ)/1000 ≤ 1) :
    ValidChoice s rows P := by
  intro f bit shape
  have e := P.indicator global hd limit ((s.k:ℝ)/s.m) bit
  rw [rate] at e
  obtain ⟨hl,hu⟩ := P.binary_range bit
  exact choose_le eta (chord_le P (by positivity) cap bit)
    (fun _ hd => second_le e hd hl hu (by positivity)) (cert _ _ hl hu e) shape

end
end RadiusChord
#print axioms RadiusChord.all_choices
