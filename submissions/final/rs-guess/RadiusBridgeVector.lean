import RadiusFastTable

namespace FastVec
open RadiusHistory RadiusHistory.Band RadiusCollect
noncomputable section

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div

def stepLog (r : ℕ) (s : RadiusLog.State) : RadiusLog.State :=
  let u := s.z *ₙ s.z /ₙ r
  cond (Nat.ble (2 *ₙ r) u) ⟨2 *ₙ s.e +ₙ 1, u /ₙ 2⟩ ⟨2 *ₙ s.e,u⟩

def fastLower (a b r n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => RadiusLog.State)
    (RadiusLog.start a b r)
    (fun _ s => stepLog r s) n).e

def raw (a b : ℕ) := fastLower (2^64*a) b (2^60) 24

def amt (a b : ℕ) := Band.scaled (raw a b)

open TiltFloor
def columns (k m l h : ℕ) : Ends :=
  let a := k*Y
  if l = 0 then
    let low := amt a (m*h)
    let high := -amt m a
    ⟨low,low,high,high⟩
  else
    let w := loss l h
    ⟨amt a (m*l)-w,amt a (m*h)-w,-amt (m*l) a,-amt (m*h) a⟩

def vector (k m n l h c step lo hi : ℕ) (cs : List Cut) (u v : ℕ → CutTicks) : Vec :=
  let e := FastVec.columns k m l h
  let a : ℤ := lo*step*100000
  let b : ℤ := hi*step*100000
  [(Site.support m n l h l,Site.support m n l h h),
    (Site.freq k m l,Site.freq k m h),(e.ll-b,e.lh-b),(a-e.ul,a-e.uh)] ++
    cs.map (cutPair c l h u v)

theorem step_eq (r : ℕ) (s : RadiusLog.State) : stepLog r s = RadiusLog.step r s := by
  simp only [stepLog,RadiusLog.step,Nat.mul_eq,show ∀ x y, Nat.div x y = x / y from fun _ _ => rfl,Nat.add_eq]
  cases h : (2*r).ble (s.z*s.z/r)
  · have u : ¬ 2*r ≤ s.z*s.z/r := by rw [← Nat.ble_eq,h]; decide
    simp [lt_of_not_ge u]
  · have u : 2*r ≤ s.z*s.z/r := by rw [← Nat.ble_eq,h]
    simp [not_lt.mpr u]

theorem raw_eq (a b : ℕ) : raw a b = Band.raw a b := by
  have eq : fastLower = RadiusLog.lower := by
    funext x y r n
    simp only [fastLower,RadiusLog.lower,step_eq]
  unfold raw Band.raw
  rw [eq]

theorem columns_eq (k m l h : ℕ) : columns k m l h = Band.columns k m l h := by
  simp only [columns,amt,raw_eq,Band.columns,Band.down]

theorem vector_eq (k m n l h c step lo hi : ℕ) (cs : List Cut) (u v : ℕ → CutTicks) :
    vector k m n l h c step lo hi cs u v = RadiusCollect.vector k m n l h c step lo hi cs u v := by
  simp only [vector,columns_eq,RadiusCollect.vector]

open RadiusCollect.Scalar

def cuts (l h x i : ℕ) : CutTicks :=
  let j := i -ₙ 1
  let g := FastTable.data l h ⟨i,1⟩
  let v := FastTable.mass x j *ₙ 100000000000
  let d := Nat.pow Y i
  cond (Nat.beq i 0) (Scalar.cuts l h x i)
    ⟨Int.subNatNat 10000000 (FastTable.ceil (FastTable.ceil v d +ₙ g.gap2) 10000),
     Int.subNatNat (FastTable.ceil (200000000000 +ₙ 3 *ₙ g.gap3 -ₙ v /ₙ d) 10000) 10000000⟩

theorem cuts_eq (l h x : ℕ) : cuts l h x = Scalar.cuts l h x := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    have hne : (i+1).beq 0 = false := by rfl
    simp only [cuts,hne,Bool.cond_false,FastTable.data_eq,Int.subNatNat_eq_coe]
    rfl

end
end FastVec
