import RadiusGroupCuts

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusChord RadiusShorten.Grouped
noncomputable section

def lines (k m n l h c : ℕ) (lo hi : ℝ) (cs : List Cut) (tails : ℕ → Bracket) :=
  commonLines k m n l h lo hi ++ cs.map (cutLine (tiltBracket c l h) tails)

theorem directed.join {t : ℝ} {a b : List Line} {x y : List ℝ}
    (l : directed t a x) (r : directed t b y) : directed t (a++b) (x++y) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem lines_sound {k m n l h c : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (sk : k*TiltFloor.Y ≤ 2^64) (sm : m*TiltFloor.Y ≤ 2^64)
    (lh : l < h) (fit : h ≤ TiltFloor.Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hy : 0 < mix t (TiltFloor.coord l) (TiltFloor.coord h))
    (hc : c ≤ TiltFloor.Y) (A B d : ℕ) (peak : TiltFloor.coord c = d/(1000:ℝ))
    (lo hi : ℝ) (cs : List Cut) (tails : ℕ → Bracket)
    (ok : ∀ a ∈ cs, a.index ≠ 0 → (tails a.index).holds t
      (nextHit a.index (mix t (TiltFloor.coord l) (TiltFloor.coord h)))) :
    let y := mix t (TiltFloor.coord l) (TiltFloor.coord h)
    let xs := lines k m n l h c lo hi cs tails
    Inputs (Data.make k m A B d (m/n) lo hi cs y) t (leftAt xs) (rightAt xs) := by
  have root := TiltFloor.columns_sound hc lh.le ht ht'
  dsimp only at root
  rw [peak] at root
  have cuts := cuts_sound d cs (tiltBracket c l h) tails t _ root ok
  have pref := prefix_sound hk hm hn sk sm lh fit ht ht' hy lo hi
  apply directed.sound
  exact directed.join pref cuts

end
end RadiusCollect
#print axioms RadiusCollect.lines_sound
