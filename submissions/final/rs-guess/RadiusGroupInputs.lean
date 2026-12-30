import RadiusGroupCover
import RadiusSite

namespace RadiusCollect
open RadiusHistory RadiusHistory.Band RadiusChord RadiusShorten.Grouped
noncomputable section

structure Line where
  left : ℝ
  right : ℝ

def Line.atT (a : Line) (t : ℝ) := mix t a.left a.right
def Line.offset (a : Line) (c : ℝ) := Line.mk (a.left-c) (a.right-c)
def Line.reverse (a : Line) (c : ℝ) := Line.mk (c-a.left) (c-a.right)

theorem Line.off_le {a : Line} {t x : ℝ} (h : a.atT t ≤ x) (c : ℝ) :
    (a.offset c).atT t ≤ x-c := by
  unfold offset atT mix at *
  dsimp only
  linarith

theorem Line.rev_le {a : Line} {t x : ℝ} (h : x ≤ a.atT t) (c : ℝ) :
    (a.reverse c).atT t ≤ c-x := by
  unfold reverse atT mix at *
  dsimp only
  linarith

def leftAt (xs : List Line) (i : ℕ) := ((xs[i]?).map Line.left).getD 0
def rightAt (xs : List Line) (i : ℕ) := ((xs[i]?).map Line.right).getD 0

def directed (t : ℝ) (xs : List Line) (ys : List ℝ) :=
  List.Forall₂ (fun a y => a.atT t ≤ y) xs ys

theorem directed.sound {t : ℝ} {d : Data} {xs : List Line} (ok : directed t xs d.inputs) :
    Inputs d t (leftAt xs) (rightAt xs) := by
  unfold Inputs
  generalize d.inputs = ys at *
  induction ok with
  | nil => simp [leftAt,rightAt,mix]
  | cons h _ ih =>
    intro i
    cases i with
    | zero => exact h
    | succ i => exact ih i

def pair (a b : ℤ) : Line := ⟨TiltFloor.score a,TiltFloor.score b⟩

def commonLines (k m n l h : ℕ) (lo hi : ℝ) : List Line :=
  let e := Band.columns k m l h
  [pair (Site.support m n l h l) (Site.support m n l h h),
    pair (Site.freq k m l) (Site.freq k m h),
    (pair e.ll e.lh).offset hi,(pair e.ul e.uh).reverse lo]

theorem prefix_sound {k m n l h : ℕ} (hk : 0 < k) (hm : 0 < m) (hn : 0 < n)
    (sk : k*TiltFloor.Y ≤ 2^64) (sm : m*TiltFloor.Y ≤ 2^64)
    (lh : l < h) (fit : h ≤ TiltFloor.Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hy : 0 < mix t (TiltFloor.coord l) (TiltFloor.coord h)) (lo hi : ℝ) :
    let y := mix t (TiltFloor.coord l) (TiltFloor.coord h)
    let x := clamped (k/(m:ℝ)) (1/10^10) y
    directed t (commonLines k m n l h lo hi) [m/(n:ℝ)/y-1,y-k/(m:ℝ),x-hi,lo-x] := by
  have b := Band.columns_sound hk hm sk sm lh fit ht ht'
  have one : TiltFloor.coord 1 = 1/10^10 := by norm_num [TiltFloor.coord,TiltFloor.Y]
  dsimp only at b
  rw [one] at b
  dsimp only [commonLines,directed]
  refine List.Forall₂.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  all_goals dsimp only [pair,Line.atT]
  · exact Site.support_bound (m:=m) (l:=l) (h:=h) ht ht' hn lh hy
  · exact Site.frequency_bound (l:=l) (h:=h) (k:=k) ht ht' hm
  · apply Line.off_le
    exact b.1
  · apply Line.rev_le
    exact b.2

end
end RadiusCollect
#print axioms RadiusCollect.prefix_sound
