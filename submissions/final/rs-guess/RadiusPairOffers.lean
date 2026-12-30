import RadiusPairLower

namespace RadiusHistory.AuxDebit.PairCheck
noncomputable section

def extra (tab l h b low : ℕ) (o : Offer) :=
  bif Nat.blt b o.t then
    o.j * rate tab 0 (index ((column l h o.t false).h.prior - low))
  else 0

def payment (tab l h b low : ℕ) (x : ℝ) (o : Offer) :=
  (↑(o.r*S:ℕ):ℝ)*((M:ℝ)^3 * hit (o.t-1) x) +
  (↑(o.v*S + extra tab l h b low o:ℕ):ℝ)*((M:ℝ)^3 * Cell.scaled (marks (o.t-1)) x)

def total (tab l h b low : ℕ) (os : List Offer) :=
  os.foldr (add tab l h b low) ⟨0,0,0,0,0,0⟩

set_option maxRecDepth 4096 in
theorem offers (C : Cell) (tab l h b low : ℕ) (os : List Offer)
    (hl : C.l = coord l) (hh : C.h = coord h) (lh : l ≤ h) (hm : h ≤ M)
    (ok : ∀ o ∈ os, 2 ≤ o.t) :
    let a := total tab l h b low os
    Lower C (fun x => (os.map (payment tab l h b low x)).sum)
      a.l a.h ((a.pos:ℝ)-a.neg) := by
  induction os with
  | nil =>
    constructor <;> simp [total,Cell.err,RadiusChord.mix]
  | cons o os ih =>
    obtain ⟨ho,tail⟩ := List.forall_mem_cons.mp ok
    let a := total tab l h b low os
    let f := column l h o.t false
    let r := o.r*S
    let v := o.v*S + extra tab l h b low o
    have eq : o.t-2+2 = o.t := Nat.sub_add_cancel ho
    have ep : o.t-2+1 = o.t-1 := by omega
    have pair := trial_columns C l h hl hh lh hm (o.t-2)
    simp only [eq,ep] at pair
    have term := ((pair.1.mul r).add (pair.2.1.mul v)).add (ih tail)
    have addN (i j : ℕ) : Nat.add i j = i+j := rfl
    have mulN (i j : ℕ) : Nat.mul i j = i*j := rfl
    have subN (i j : ℕ) : Nat.sub i j = i-j := rfl
    have cube : Nat.pow M 3 = M^3 := by decide +kernel
    simp only [List.map_cons,List.sum_cons,total,List.foldr_cons,add,cube,addN,mulN,subN]
    change Lower C _
      (↑(a.l+r*(M^3-f.l.highDef)+v*f.l.marks:ℕ))
      (↑(a.h+r*(M^3-f.h.highDef)+v*f.h.marks:ℕ))
      ((↑(a.pos+r*f.hp+v*f.mp:ℕ):ℝ)-↑(a.neg+r*f.hn+v*f.mn:ℕ))
    have el : (↑(a.l+r*(M^3-f.l.highDef)+v*f.l.marks:ℕ):ℝ) =
        r*(↑(M^3-f.l.highDef:ℕ):ℝ)+v*(f.l.marks:ℝ)+a.l := by
      simp only [Nat.cast_add,Nat.cast_mul]
      ring
    have eh : (↑(a.h+r*(M^3-f.h.highDef)+v*f.h.marks:ℕ):ℝ) =
        r*(↑(M^3-f.h.highDef:ℕ):ℝ)+v*(f.h.marks:ℝ)+a.h := by
      simp only [Nat.cast_add,Nat.cast_mul]
      ring
    have ew : (↑(a.pos+r*f.hp+v*f.mp:ℕ):ℝ)-↑(a.neg+r*f.hn+v*f.mn:ℕ) =
        r*((f.hp:ℝ)-f.hn)+v*((f.mp:ℝ)-f.mn)+((a.pos:ℝ)-a.neg) := by
      simp only [Nat.cast_add,Nat.cast_mul]
      ring
    rw [el,eh,ew]
    exact term

end
end RadiusHistory.AuxDebit.PairCheck
#print axioms RadiusHistory.AuxDebit.PairCheck.offers
