import RadiusGroupCompile

namespace RadiusCollect.Formula
open RadiusSlotWord RadiusAffine RadiusAlign RadiusSign
noncomputable section

variable (q : Formula)

abbrev Inputs := Fin q.linear.length
abbrev Slots := Fin q.squares.length

def coeff (j : q.Inputs) := (q.linear.get j).coeff
def pos (j : q.Inputs) := (q.coeff j).toNat
def neg (j : q.Inputs) := (-(q.coeff j)).toNat
def word (j : q.Slots) := (q.squares.get j).word
def weight (j : q.Slots) := (q.squares.get j).weight

structure Packet where
  bias : ℕ
  shift : q.Inputs → ℕ
  linear : q.Inputs → ℕ → ℕ
  lo : q.Slots → ℕ → ℕ
  hi : q.Slots → ℕ → ℕ
  corr : ℕ → ℕ → ℕ
  active : Finset ℕ

namespace Packet
variable {q} (a : q.Packet)

def check := RadiusEndpointSign.check Finset.univ Finset.univ q.pos q.neg q.word q.weight
  a.bias (fun j => column (a.linear j)) (fun j => column (a.lo j))
  (fun j => column (a.hi j)) (fun j => column (a.corr j)) (maskFor a.active)

structure Fits : Prop where
  length : q.linear.length ≤ 4096
  count : q.squares.length ≤ 4096
  size : H-1 ≤ a.bias+S*2^144 ∧ a.bias ≤ H-1+S*2^144
  pos : ∀ j, q.pos j ≤ 2^80
  neg : ∀ j, q.neg j ≤ 2^80
  weight : ∀ j, q.weight j ≤ 2^63
  lin : ∀ j, ∀ i ∈ lanes, a.linear j i ≤ 2^63
  lo : ∀ j, ∀ i ∈ lanes, a.lo j i ≤ 2*K
  hi : ∀ j, ∀ i ∈ lanes, a.hi j i ≤ 2*K
  corr : ∀ j, ∀ i ∈ lanes, a.corr j i ≤ 2*K
  active : a.active ⊆ lanes
  bias : (a.bias:ℤ)+1 = H + S*(q.fixed - ∑ j, q.coeff j*a.shift j)

structure Encodes (i : ℕ) (p : Point) : Prop where
  lin : ∀ j, (a.linear j i:ℤ) = (q.linear.get j).value p + a.shift j
  lo : ∀ j, let x := q.squares.get j
            (a.lo j i:ℤ) = (x.ticks p).bot/x.count + K
  hi : ∀ j, let x := q.squares.get j
            (a.hi j i:ℤ) = -((-((x.ticks p).tip:ℤ))/x.count) + K
  corr : ∀ j, (a.corr j i:ℤ) = p.input (j+2) + K

theorem as_sum {α : Type} (xs : List α) (f : α → ℤ) :
    (xs.map f).sum = ∑ j : Fin xs.length, f (xs.get j) := by
  calc
    _ = ((List.ofFn xs.get).map f).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn,List.sum_ofFn]; rfl

theorem positive (fit : a.Fits) (ok : a.check = true)
    (i : ℕ) (hi : i ∈ a.active) (p : Point) (enc : a.Encodes i p) :
    0 < eval p q := by
  have coeff_eq (j) : (q.pos j:ℤ)-q.neg j = q.coeff j := Int.toNat_sub_toNat_neg _
  have cert := packed_positive Finset.univ Finset.univ q.pos q.neg q.word q.weight
    a.bias a.linear a.lo a.hi a.corr
    (by simpa [Inputs] using fit.length) (by simpa [Slots] using fit.count)
    fit.size (fun j _ => fit.pos j) (fun j _ => fit.neg j) (fun j _ => fit.weight j)
    (fun j _ => fit.lin j) (fun j _ => fit.lo j) (fun j _ => fit.hi j) fit.corr
    fit.active ok i hi a.shift (fun j => (q.linear.get j).value p)
    (fun j => (q.squares.get j).ticks p) (fun j => (q.squares.get j).count)
    p.input q.fixed (fun j _ => enc.lin j) (fun j _ => enc.lo j) (fun j _ => enc.hi j)
    enc.corr (by simp only [coeff_eq]; exact fit.bias)
  simp only [coeff_eq] at cert
  rw [eval,as_sum,as_sum]
  exact cert

end Packet

theorem plan_positive (plan : Plan) (e : ℕ) (cs : List ℕ)
    (ok : ∀ x ∈ merge plan.rows, Signs x)
    (a : (compile plan e cs).Packet) (fit : a.Fits) (test : a.check = true)
    (i : ℕ) (hi : i ∈ a.active) (p : Point) (enc : a.Encodes i p) :
    0 < plan.sign e cs p.input p.table := by
  rw [← eval_compile p plan e cs ok]
  exact a.positive fit test i hi p enc

end
end RadiusCollect.Formula
#print axioms RadiusCollect.Formula.plan_positive
