import RadiusGroupDirected

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusChord RadiusShorten.Grouped
noncomputable section

def Outward (q p : Bracket) :=
  q.lower.left ≤ p.lower.left ∧ q.lower.right ≤ p.lower.right ∧
  p.upper.left ≤ q.upper.left ∧ p.upper.right ≤ q.upper.right

def EndsOK (a b : Column) (l h : ℝ) (k : Range) :=
  0 < k.start ∧ 0 < k.count ∧
  RowOK l h l (k.start-1) k.count a ∧ RowOK l h h (k.start-1) k.count b

/-- Only endpoint comparisons. There is no quantifier over sites or frequencies. -/
structure EndpointProof (p : Plan) (dual : List ℕ) (eta : ℝ) (cs : List Cut)
    (l h : ℕ) (tails : ℕ → Bracket) (xs : List Line) (a b : Range → Column) : Prop where
  left : 0 < p.endpoint eta dual (leftAt xs) a
  right : 0 < p.endpoint eta dual (rightAt xs) b
  cuts : ∀ c ∈ cs, c.index ≠ 0 →
    Outward (tails c.index) (tailBracket c.index (coord l) (coord h))
  ranges : ∀ x ∈ merge p.rows, EndsOK (a x.key) (b x.key) (coord l) (coord h) x.key

theorem endpoint_sound {k m n l h c : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (sk : k*TiltFloor.Y ≤ 2^64) (sm : m*TiltFloor.Y ≤ 2^64)
    (lh : l < h) (fit : h ≤ TiltFloor.Y) (hc : c ≤ TiltFloor.Y)
    (A B d : ℕ) (peak : TiltFloor.coord c = d/(1000:ℝ))
    (lo hi : ℝ) (cs : List Cut) (p : Plan) (dual : List ℕ) (tails : ℕ → Bracket)
    (a b : Range → Column)
    (proof : EndpointProof p dual (B/A) cs l h tails (lines k m n l h c lo hi cs tails) a b) :
    Task.localCell ⟨p,dual,Data.make k m A B d (m/n) lo hi cs,B/A⟩ l h := by
  let xs := lines k m n l h c lo hi cs tails
  refine ⟨⟨coord l,coord h,leftAt xs,rightAt xs,a,b⟩,rfl,rfl,proof.left,proof.right,?_⟩
  intro t ht ht' hy
  have w : Window (coord l) (coord h) t :=
    ⟨by unfold coord TiltFloor.coord TiltFloor.Y; positivity,Band.coord_mono lh.le,
      (Band.coord_mono fit).trans (by norm_num [TiltFloor.coord,TiltFloor.Y]),ht,ht'⟩
  constructor
  · apply lines_sound hk hm hn sk sm lh fit ht ht' hy hc A B d peak
    intro z hz ne
    obtain ⟨ll,lr,ul,ur⟩ := proof.cuts z hz ne
    have exactTail := tail_correct w z.index
    exact ⟨(blend_mono ht ht' ll lr).trans exactTail.1,
      exactTail.2.trans (blend_mono ht ht' ul ur)⟩
  · intro x hx
    obtain ⟨start,size,left,right⟩ := proof.ranges x hx
    let site := Data.make k m A B d (m/n) lo hi cs (mix t (coord l) (coord h))
    have cover := row_covers w _ _ size _ _ left right site rfl
      (show 0 ≤ (B:ℝ)/A by positivity)
    rw [Nat.sub_add_cancel start] at cover
    exact cover

end
end RadiusCollect
#print axioms RadiusCollect.endpoint_sound

namespace RadiusCollect
open RadiusCover
theorem strengthen (P Q : ℕ → ℕ → ℕ → Prop)
    (imp : ∀ l h i, P l h i → Q l h i)
    (tree : Tree) (l h : ℕ) (test : localProofs P tree l h) :
    localProofs Q tree l h := by
  induction tree generalizing l h with
  | stop m => exact fun i hi => imp l h i (test i hi)
  | fork m a b ia ib =>
    rw [localProofs] at test ⊢
    exact ⟨fun i hi => imp l h i (test.1 i hi),ia _ _ test.2.1,ib _ _ test.2.2⟩
end RadiusCollect
