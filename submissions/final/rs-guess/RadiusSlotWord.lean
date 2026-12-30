namespace RadiusSlotWord
noncomputable section

structure Correction where
  index : Nat
  coefficient : Nat
structure Slot where
  shape : Int
  center : Nat
  plus : List Correction
  minus : List Correction

-- Each group has one price word and two independent slot words.
def bits (n offset size : Nat) : Nat := Nat.mod (Nat.shiftRight n offset) (Nat.pow 2 size)

def corrections (k : Nat) : Nat → List Correction :=
  Nat.rec (motive := fun _ => Nat → List Correction) (fun _ => [])
    (fun _ rest n => ⟨bits n 0 4, bits n 4 23⟩ :: rest (Nat.shiftRight n 27)) k

def unpackSlot (n : Nat) : Slot :=
  let plus := bits n 40 3
  ⟨Int.ofNat (bits n 0 20) - 256, bits n 20 20,
   corrections plus (Nat.shiftRight n 46),
   corrections (bits n 43 3) (Nat.shiftRight n (46+27*plus))⟩

def K : Nat := 2^32
def G : Nat := 2^60
def D : Nat := 1000000

def weight (cs : List Correction) := (cs.map Correction.coefficient).sum
def dot (cs : List Correction) (v : Nat → Nat) :=
  (cs.map (fun c => c.coefficient * v c.index)).sum

def upper (z u : Nat) (cs : List Correction) (v : Nat → Nat) :=
  G - D*(K+z) + K*weight cs + D*u - dot cs v

def lower (z l : Nat) (cs : List Correction) (v : Nat → Nat) :=
  G + D*(K+z) + K*weight cs - (D*l + dot cs v)

theorem bits_lt (n a b : Nat) : bits n a b < 2^b :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))

theorem cost (k n : Nat) : weight (corrections k n) ≤ k*2^23 := by
  induction k generalizing n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    change bits n 4 23 + weight (corrections k (n >>> 27)) ≤ _
    rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _) (Nat.le_of_lt (bits_lt n 4 23))

theorem decoded (n : Nat) :
    (unpackSlot n).center < 2^20 ∧
    weight (unpackSlot n).plus ≤ 7*2^23 ∧ weight (unpackSlot n).minus ≤ 7*2^23 := by
  refine ⟨bits_lt n 20 20,?_,?_⟩
  · exact Nat.le_trans (cost _ _) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (bits_lt n 40 3)))
  · exact Nat.le_trans (cost _ _) (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (bits_lt n 43 3)))

theorem dot_bound (cs : List Correction) (v : Nat → Nat) (h : ∀ j, v j ≤ 2*K) :
    dot cs v ≤ weight cs * (2*K) := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    change c.coefficient * v c.index + dot cs v ≤
      (c.coefficient + weight cs) * (2*K)
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) ih

/-- The format supplies enough headroom even on lanes outside the leaf mask. -/
theorem arms (n l u : Nat) (v : Nat → Nat)
    (hl : l ≤ 2*K) (hu : u ≤ 2*K) (hv : ∀ j, v j ≤ 2*K) :
    let s := unpackSlot n
    let x := upper (10*s.center) u s.plus v
    let y := lower (10*s.center) l s.minus v
    G/2 ≤ x ∧ x < G+G/2 ∧ G/2 ≤ y ∧ y < G+G/2 := by
  obtain ⟨hc,hp,hm⟩ := decoded n
  have p := dot_bound (unpackSlot n).plus v hv
  have m := dot_bound (unpackSlot n).minus v hv
  simp only [upper,lower,D,G,K] at *
  omega

end
end RadiusSlotWord
#print axioms RadiusSlotWord.arms
