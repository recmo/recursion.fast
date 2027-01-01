import RadiusLiteral
import RadiusBridgeVector
namespace RadiusCollect.Literal.Church
open RadiusHistory RadiusHistory.Band Scalar Scalar.FastTable
noncomputable section

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
abbrev V := ℕ → ℤ
abbrev A := Range → FastTable.Pair

structure Co where
  ev : V → (ℤ → ℕ) → ℕ
  raw : List RadiusSlotWord.Correction
  eq : ∀ v f, ev v f = Fast.dotN v f raw

def cn : Co := ⟨fun _ _ => 0,[],fun _ _ => rfl⟩
def cc (i c : ℕ) (z : Co) : Co :=
  ⟨fun v f => c *ₙ f (v (i +ₙ 2)) +ₙ z.ev v f,⟨i,c⟩::z.raw,
    by intros; simp only [z.eq]; rfl⟩

structure Te where
  ev : V → Price → ℕ → ℕ → ℕ
  raw : List Term
  eq : ∀ v a r e, ev v a r e = raw.foldr (fun x z => charge a v r e x +ₙ z) 0

def tn : Te := ⟨fun _ _ _ _ => 0,[],fun _ _ _ _ => rfl⟩
def tc (p q c : ℕ) (l h : Co) (z : Te) : Te :=
  ⟨fun v a r e =>
    let b := 10000000 *ₙ c
    let u := 1000000 *ₙ FastTable.ceil a.tip r +ₙ l.ev v Fast.neg -ₙ (b +ₙ l.ev v Int.toNat)
    let d := b +ₙ 1000000 *ₙ FastTable.ceil a.botN r +ₙ h.ev v Fast.neg -ₙ
      (10000000000000 +ₙ h.ev v Int.toNat)
    p *ₙ 1000000000000 *ₙ (a.scatter +ₙ e *ₙ 10000 *ₙ a.history) +ₙ
      q *ₙ Nat.pow (u +ₙ (d -ₙ u)) 2 +ₙ z.ev v a r e,
    ⟨p,q,c,l.raw,h.raw⟩::z.raw,
    by intros; simp only [z.eq,l.eq,h.eq]; rfl⟩

structure Si where
  ev : V → Price → ℕ → ℕ → ℕ
  raw : Side
  eq : ∀ v a r e, ev v a r e = debit a v r e raw

def sd (b t : ℕ) (s : Te) : Si :=
  ⟨fun v a r e => (b *ₙ a.botN +ₙ t *ₙ a.tip) *ₙ 10000000000000000000 +ₙ s.ev v a r e,
    ⟨b,t,s.raw⟩,by intros; simp only [s.eq]; rfl⟩

structure Ro where
  g : A → ℕ
  l : V → A → ℕ → ℕ
  raw : List Row
  eg : ∀ a, g a = raw.foldr (fun x z => gain (a x.key) x +ₙ z) 0
  el : ∀ v a e, l v a e = raw.foldr (fun x z => loss (a x.key) v e x +ₙ z) 0

def rn : Ro := ⟨fun _ => 0,fun _ _ _ => 0,[],fun _ => rfl,fun _ _ _ => rfl⟩
def rc (k r i j : ℕ) (o t : Si) (z : Ro) : Ro :=
  ⟨fun a => let b := a ⟨k,r⟩; (i *ₙ b.idxP +ₙ j *ₙ b.idxN) *ₙ 10000000000000000000 +ₙ z.g a,
   fun v a e =>
     let b := a ⟨k,r⟩
     (j *ₙ b.idxP +ₙ i *ₙ b.idxN) *ₙ 10000000000000000000 +ₙ
       o.ev v b.one r e +ₙ t.ev v b.two r e +ₙ z.l v a e,
   ⟨⟨k,r⟩,i,j,o.raw,t.raw⟩::z.raw,
   by intros; simp only [z.eg]; rfl,
   by intros; simp only [z.el,o.eq,t.eq]; rfl⟩

/-- Keep the vector argument unchanged so each lookup reduces independently of
the number of preceding coefficients. -/
def dualFrom (cs : List ℕ) (v : ℕ → ℤ) : ℕ → ℤ :=
  List.rec (motive := fun _ => ℕ → ℤ) (fun _ => 0)
    (fun c _ t i => cond (Nat.beq c 0) (t (Nat.succ i)) (c*v i + t (Nat.succ i))) cs

theorem dualFrom_eq (cs : List ℕ) (v : ℕ → ℤ) (i : ℕ) :
    dualFrom cs v i = dualInt cs (fun j => v (i+j)) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    change cond (Nat.beq c 0) (dualFrom cs v i.succ)
      (c*v i + dualFrom cs v i.succ) = _
    rw [ih, dualInt]
    have h : (fun j => v (i.succ+j)) = (fun j => v (i+(j+1))) := by
      funext j
      rw [Nat.succ_add]
      rfl
    rw [h]
    cases c with
    | zero => simp
    | succ c => rfl

theorem dual_eq (cs : List ℕ) (v : ℕ → ℤ) :
    dualFrom cs v 0 = dualInt cs v := by
  simp only [dualFrom_eq, Nat.zero_add]

def pos (base : ℤ) (xs : Ro) (e : ℕ) (dual : List ℕ) (v : V) (a : A) :=
  let b := base + 100*dualFrom dual v 0*10^19
  Nat.ble (Nat.succ (Fast.neg b +ₙ xs.l v a e)) (b.toNat +ₙ xs.g a)

-- Every interval for this leaf uses the same range keys.
def validRows (xs : Ro) := xs.raw.all (fun x => validRange x.key)

def passedC (base : ℤ) (xs : Ro) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :=
  let vs := FastVec.vector k m n l h c step lo hi cs (FastVec.cuts l h l) (FastVec.cuts l h h)
  decide (l < h) && decide (h ≤ TiltFloor.Y) &&
    pos base xs e dual (leftInt vs) (Scalar.fastPair l h l) &&
    pos base xs e dual (rightInt vs) (Scalar.fastPair l h h)

theorem passedC_eq {xs : Ro} (valid : validRows xs = true)
    (base : ℤ) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ) :
    passedC base xs dual e cs k m n l h c step lo hi =
      Literal.passed base xs.raw dual e cs k m n l h c step lo hi := by
  unfold validRows at valid
  simp only [passedC,Literal.passed,valid,Bool.and_true,FastVec.vector_eq,FastVec.cuts_eq,
    pos,positive,dual_eq,xs.eg,xs.el]

end
end RadiusCollect.Literal.Church
