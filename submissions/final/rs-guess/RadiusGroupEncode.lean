import RadiusGroupPacket

namespace RadiusCollect.Formula
open RadiusSlotWord RadiusAffine RadiusAlign RadiusSign
noncomputable section

def Within (d : ℕ) (x : ℤ) := -(d:ℤ) ≤ x ∧ x ≤ d

def translate (d : ℕ) (x : ℤ) := (x + d).toNat

theorem translate_eq {d : ℕ} {x : ℤ} (h : Within d x) :
    (translate d x:ℤ) = x + d := Int.toNat_of_nonneg (by obtain ⟨_,_⟩ := h; omega)

theorem translate_le {d : ℕ} {x : ℤ} (h : Within d x) :
    translate d x ≤ 2*d := by
  have := translate_eq h
  obtain ⟨_,_⟩ := h
  omega

variable (q : Formula)

def low (j : q.Slots) (p : Point) :=
  let x := q.squares.get j
  (x.ticks p).bot/x.count

def high (j : q.Slots) (p : Point) :=
  let x := q.squares.get j
  (-((-((x.ticks p).tip:ℤ))/x.count))

def offset (d : q.Inputs → ℕ) := q.fixed - ∑ j, q.coeff j*d j

def encode (d : q.Inputs → ℕ) (ps : ℕ → Point) (m : Finset ℕ) : q.Packet where
  bias := ((H:ℤ)-1+S*q.offset d).toNat
  shift := d
  linear := fun j i => translate (d j) ((q.linear.get j).value (ps i))
  lo := fun j i => translate K (q.low j (ps i))
  hi := fun j i => translate K (q.high j (ps i))
  corr := fun j i => translate K ((ps i).input (j+2))
  active := m

structure Limits (d : q.Inputs → ℕ) : Prop where
  length : q.linear.length ≤ 4096
  count : q.squares.length ≤ 4096
  bias : Within (2^144) (q.offset d)
  coeff : ∀ j, Within (2^80) (q.coeff j)
  weight : ∀ j, q.weight j ≤ 2^63
  shift : ∀ j, d j ≤ 2^62

structure Values (d : q.Inputs → ℕ) (p : Point) : Prop where
  lin : ∀ j, Within (d j) ((q.linear.get j).value p)
  lo : ∀ j, Within K (q.low j p)
  hi : ∀ j, Within K (q.high j p)
  corr : ∀ j, Within K (p.input (j+2))

theorem bias_ok (x : ℤ) (hx : Within (2^144) x) :
    let b := ((H:ℤ)-1+S*x).toNat
    (H-1 ≤ b+S*2^144 ∧ b ≤ H-1+S*2^144) ∧ (b:ℤ)+1 = H + S*x := by
  unfold Within at hx
  norm_num [H,S] at *
  omega

variable {q} {d : q.Inputs → ℕ} {ps : ℕ → Point} {m : Finset ℕ}

theorem fits (lim : q.Limits d) (valid : ∀ i ∈ lanes, q.Values d (ps i))
    (hm : m ⊆ lanes) : (q.encode d ps m).Fits := by
  have hb := bias_ok _ lim.bias
  refine ⟨lim.length,lim.count,hb.1,?_,?_,lim.weight,?_,?_,?_,?_,hm,hb.2⟩
  · intro j
    exact Int.toNat_le.mpr (lim.coeff j).2
  · intro j
    exact Int.toNat_le.mpr (neg_le.mpr (lim.coeff j).1)
  · intro j i hi
    exact (translate_le ((valid i hi).lin j)).trans
      ((Nat.mul_le_mul_left 2 (lim.shift j)).trans (by decide))
  · exact fun j i hi => translate_le ((valid i hi).lo j)
  · exact fun j i hi => translate_le ((valid i hi).hi j)
  · exact fun j i hi => translate_le ((valid i hi).corr j)

theorem encodes (i : ℕ) (v : q.Values d (ps i)) :
    (q.encode d ps m).Encodes i (ps i) :=
  ⟨fun j => translate_eq (v.lin j),fun j => translate_eq (v.lo j),
    fun j => translate_eq (v.hi j),fun j => translate_eq (v.corr j)⟩

end
end RadiusCollect.Formula
#print axioms RadiusCollect.Formula.fits
