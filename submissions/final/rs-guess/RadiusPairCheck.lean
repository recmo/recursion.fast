import RadiusPowerBlock
import RadiusAuxInteger

namespace RadiusHistory.AuxDebit.PairCheck

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixr:80 " ^ₙ " => Nat.pow
def M : Nat := 100000000000000
def S : Nat := 16777216
def step : Nat := 97656250000
def grid : Nat := step *ₙ M *ₙ M

structure Point where
  upper : Nat
  p : Nat
  big : Nat
  lowDef : Nat
  highDef : Nat
  marks : Nat
  upperMarks : Nat
  prior : Nat

def point (t z : Nat) : Point :=
  let n := t -ₙ 1
  let a := Block.lower M z (t -ₙ 2)
  let A := min M (a +ₙ (t -ₙ 2) /ₙ 64 +ₙ 1)
  let p := a *ₙ (M -ₙ z)
  let P := A *ₙ (M -ₙ z)
  let u := M +ₙ n *ₙ z
  let v := 2 *ₙ M +ₙ (t -ₙ 2) *ₙ z
  let w := t *ₙ z *ₙ M ^ₙ 2
  ⟨A,p,P,u *ₙ p,u *ₙ P,w +ₙ v *ₙ p -ₙ 2 *ₙ M ^ₙ 3,w +ₙ v *ₙ P -ₙ 2 *ₙ M ^ₙ 3,M ^ₙ 3 -ₙ M *ₙ (M +ₙ (t -ₙ 2) *ₙ z) *ₙ a⟩

structure Column where
  l : Point
  h : Point
  hp : Nat
  hn : Nat
  mp : Nat
  mn : Nat

def column (l h t : Nat) (neg : Bool) : Column :=
  let a := point t l
  let b := point t h
  let d := h -ₙ l
  let n := t -ₙ 1
  let k := n *ₙ d
  let r := (t -ₙ 2) *ₙ d
  let u := k *ₙ a.upper +ₙ b.big -ₙ a.p
  let v := a.p -ₙ (b.big +ₙ k *ₙ b.upper)
  bif neg then
    ⟨a,b,(M +ₙ n *ₙ h) *ₙ u +ₙ k *ₙ b.big,k *ₙ a.p,r *ₙ a.big,r *ₙ b.p +ₙ (2 *ₙ M +ₙ (t -ₙ 2) *ₙ l) *ₙ v⟩
  else
    ⟨a,b,k *ₙ a.big,k *ₙ b.p +ₙ (M +ₙ n *ₙ l) *ₙ v,(2 *ₙ M +ₙ (t -ₙ 2) *ₙ h) *ₙ u +ₙ r *ₙ b.big,r *ₙ a.p⟩

structure Offer where
  t : Nat
  r : Nat
  v : Nat
  j : Nat

structure Totals where
  l : Nat
  h : Nat
  pos : Nat
  neg : Nat
  hit : Nat
  marks : Nat

def index (x : Nat) := (x +ₙ grid -ₙ 1) /ₙ grid
def rate (tab i j : Nat) := min S (S *ₙ (entry tab i -ₙ entry tab j) /ₙ ((j -ₙ i) *ₙ step))

def add (tab l h b low : Nat) (o : Offer) (a : Totals) : Totals :=
  let f := column l h o.t false
  let r := o.r *ₙ S
  let s := bif Nat.blt b o.t then o.j *ₙ rate tab 0 (index (f.h.prior -ₙ low)) else 0
  let v := o.v *ₙ S +ₙ s
  ⟨a.l +ₙ r *ₙ (M ^ₙ 3 -ₙ f.l.highDef) +ₙ v *ₙ f.l.marks,
   a.h +ₙ r *ₙ (M ^ₙ 3 -ₙ f.h.highDef) +ₙ v *ₙ f.h.marks,
   a.pos +ₙ r *ₙ f.hp +ₙ v *ₙ f.mp,a.neg +ₙ r *ₙ f.hn +ₙ v *ₙ f.mn,
   a.hit +ₙ (o.t -ₙ b) *ₙ s,a.marks +ₙ s⟩

structure Row where
  c : Nat
  b : Nat
  support : Nat
  p : Nat
  y : Nat
  early : Nat
  late : Nat
  cash : Nat
  debt : Nat
  pay : Nat
  offers : List Offer

/-- Strict chord comparison. Zero from either truncated debit fails. -/
def margins (a b pad : Nat) : Bool :=
  let d := pad -ₙ (a +ₙ b)
  Nat.blt (d *ₙ d) (4 *ₙ a *ₙ b)

def check (tab : Nat) (w : Row) (l h : Nat) : Bool :=
  let a := column l h w.c false
  let b := column l h w.b true
  let i := (M ^ₙ 3 -ₙ a.l.highDef -ₙ a.h.prior) /ₙ grid
  let j := index (M ^ₙ 3 -ₙ a.h.lowDef)
  let s := rate tab i j
  let e := S *ₙ entry tab i +ₙ s *ₙ i *ₙ step
  let sums := w.offers.foldr (add tab l h w.b (M ^ₙ 3 -ₙ b.l.highDef)) ⟨0,0,0,0,0,0⟩
  let wc := w.early +ₙ w.pay *ₙ w.c *ₙ s
  let wb := w.late +ₙ sums.hit
  let mc := w.pay *ₙ (S -ₙ s)
  let mb := sums.marks
  let d := h -ₙ l
  let pos := w.y *ₙ d *ₙ d *ₙ M ^ₙ 2 +ₙ (sums.pos +ₙ mc *ₙ a.mp +ₙ mb *ₙ b.mp) *ₙ M +ₙ
    wc *ₙ (h *ₙ (a.hp -ₙ a.hn) +ₙ d *ₙ a.l.highDef) +ₙ wb *ₙ (h *ₙ (b.hp -ₙ b.hn) +ₙ d *ₙ b.h.highDef)
  let neg := (sums.neg +ₙ mc *ₙ a.mn +ₙ mb *ₙ b.mn) *ₙ M +ₙ
    wc *ₙ (l *ₙ (a.hn -ₙ a.hp) +ₙ d *ₙ a.h.lowDef) +ₙ wb *ₙ (l *ₙ (b.hn -ₙ b.hp) +ₙ d *ₙ b.l.lowDef)
  let pad := pos -ₙ neg
  let debt := w.debt +ₙ w.pay *ₙ w.c *ₙ e +ₙ w.p *ₙ M
  let net := fun (z : Nat) (x y : Point) (v : Nat) =>
    let credit := w.support +ₙ (w.cash +ₙ w.y *ₙ z) *ₙ z *ₙ M ^ₙ 2 +ₙ wc *ₙ z *ₙ (M ^ₙ 3 -ₙ x.highDef) +ₙ (v +ₙ mc *ₙ x.marks) *ₙ M
    let debit := debt *ₙ z *ₙ M ^ₙ 2 +ₙ wb *ₙ z *ₙ (M ^ₙ 3 -ₙ y.lowDef) +ₙ mb *ₙ y.upperMarks *ₙ M
    credit -ₙ debit
  margins (net l a.l b.l sums.l) (net h a.h b.h sums.h) pad

/-- A crossing lists successive endpoints, starting at zero. -/
def cut (word i : Nat) := Nat.mod (Nat.shiftRight word (47 *ₙ i)) 140737488355328

def segment (tab : Nat) (w : Row) (word n : Nat) :=
  Nat.rec (motive := fun _ => Bool) true (fun i a =>
    let l := cut word i
    let h := cut word (Nat.succ i)
    a && Nat.blt l h && check tab w l h) n

def valid (tab : Nat) (w : Row) (word n : Nat) :=
  Nat.beq (cut word 0) 0 && Nat.beq (cut word n) M && segment tab w word n

theorem cover {tab word n : Nat} {w : Row} (ok : valid tab w word n = true)
    (x : ℝ) (low : 0 ≤ x) (hi : x ≤ M) :
    ∃ l h : ℕ, l < h ∧ h ≤ M ∧ (l:ℝ) ≤ x ∧ x ≤ h ∧ check tab w l h = true := by
  simp only [valid,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨start,last⟩,good⟩ := ok
  suffices find : ∀ i, segment tab w word i = true → 0 < cut word i → x ≤ cut word i →
      ∃ l h : ℕ, l < h ∧ h ≤ cut word i ∧ (l:ℝ) ≤ x ∧ x ≤ h ∧ check tab w l h = true by
    rw [← last]
    exact find n good (by rw [last]; decide) (by rwa [last])
  intro i
  induction i with
  | zero => simp [start]
  | succ i ih =>
    intro h _ hx
    change (segment tab w word i && Nat.blt (cut word i) (cut word (i+1)) &&
      check tab w (cut word i) (cut word (i+1))) = true at h
    simp only [Bool.and_eq_true,Nat.blt_eq] at h
    rcases le_or_gt (cut word i:ℝ) x with inside|before
    · exact ⟨_,_,h.1.2,le_rfl,inside,hx,h.2⟩
    have pos : 0 < cut word i := by exact_mod_cast low.trans_lt before
    obtain ⟨l,r,lt,le,a,b,c⟩ := ih h.1.1 pos before.le
    exact ⟨l,r,lt,le.trans h.1.2.le,a,b,c⟩

end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.cover
