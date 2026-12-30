import RadiusFastSign
namespace RadiusCollect.Fast
open RadiusHistory RadiusHistory.Band RangeData Scalar Scalar.FastTable
noncomputable section

theorem ceil_eq (n r : ℕ) (hr : 0 < r) :
    (FastTable.ceil n r : ℤ) = -((-(n:ℤ))/r) := by
  let c := FastTable.ceil n r
  have lower : n ≤ r*c := ceil_le _ hr
  have upper : c*r ≤ n+r-1 := Nat.div_mul_le_self _ _
  have low : (n:ℤ) ≤ r*(c:ℤ) := by exact_mod_cast lower
  have high : (c:ℤ)*r ≤ n+(r:ℤ)-1 := by
    have q := Int.ofNat_le.mpr upper
    rw [Int.natCast_sub (by omega)] at q
    push_cast at q
    exact q
  have rp : (0:ℤ) < r := by omega
  have a := (Int.le_ediv_iff_mul_le rp).mpr
    (show -(c:ℤ)*r ≤ -(n:ℤ) by rw [neg_mul,mul_comm]; omega)
  have b := (Int.ediv_lt_iff_lt_mul rp).mpr
    (show -(n:ℤ) < (-(c:ℤ)+1)*r by rw [add_mul,neg_mul,one_mul]; omega)
  change (c:ℤ) = _
  omega

theorem dot_eq (v : ℕ → ℤ) (cs : List RadiusSlotWord.Correction) :
    (dotN v Int.toNat cs:ℤ) - dotN v neg cs = dotInt v cs := by
  induction cs with
  | nil => simp [dotN,dotInt]
  | cons c cs ih =>
    change (↑(c.coefficient*(v c.input).toNat + dotN v Int.toNat cs):ℤ) -
      ↑(c.coefficient*neg (v c.input) + dotN v neg cs) = _
    rw [dotInt,← ih]
    have eq : v c.input = ((v c.input).toNat:ℤ) - neg (v c.input) := by
      unfold neg; omega
    push_cast
    linear_combination - (c.coefficient:ℤ) * eq

theorem residual_eq (a : Price) (v : ℕ → ℤ) (r w : ℕ) (hr : 0 < r)
    (hp : a.botP = r*10000000) :
    (residual a v r w:ℤ) = residualInt a.toTicks v r w := by
  have bot : ((a.botP:ℤ)-a.botN)/r = 10000000 - FastTable.ceil a.botN r := by
    rw [hp,ceil_eq _ _ hr]
    push_cast
    rw [show (r:ℤ)*10000000-a.botN = -(a.botN:ℤ)+10000000*r by ring,
      Int.add_mul_ediv_right _ _ (by omega)]
    ring
  have hi := ceil_eq a.tip r hr
  have u := dot_eq v (RadiusSlotWord.unpackSlot w).plus
  have d := dot_eq v (RadiusSlotWord.unpackSlot w).minus
  simp only [residual,residualInt,Price.toTicks,bot,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,D,
    RadiusSlotWord.D]
  omega

theorem charge_le (a : Price) (v : ℕ → ℤ) (r e : ℕ) (x : ℕ × Terms)
    (hr : 0 < r) (hp : a.botP = r*10000000) :
    x.2.fixed*10^26 - (charge a v r e x:ℤ) ≤ costInt a.toTicks v r e x := by
  have hs : -(neg x.2.spread:ℤ) ≤ x.2.spread := by unfold neg; omega
  have hq : -(neg x.2.square:ℤ) ≤ x.2.square := by unfold neg; omega
  simp only [charge,costInt,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Price.toTicks] 
  push_cast
  rw [residual_eq a v r x.1 hr hp]
  apply le_trans (b := x.2.fixed*10^26 + (-(neg x.2.spread:ℤ))*
    (a.scatter+(e:ℤ)*10000*a.history)*10^12 +
    (-(neg x.2.square:ℤ))*(residualInt a.toTicks v r x.1)^2)
  · exact le_of_eq (by ring)
  · exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (by positivity)) (by norm_num)))
      (mul_le_mul_of_nonneg_right hq (sq_nonneg _))

theorem line_eq (a : Price) (r : ℕ) (c : ℤ) (hp : a.botP = r*10000000) :
    (c.toNat:ℤ)*r*10^26 - ((c.toNat:ℤ)*a.botN + (neg c:ℤ)*a.tip)*10^19 =
    c*(if 0 ≤ c then a.toTicks.bot else (a.toTicks.tip:ℤ))*10^19 := by
  simp only [Price.toTicks,hp,neg]
  push_cast
  split
  · rw [Int.toNat_of_nonneg (by assumption),Int.toNat_of_nonpos (by omega)]
    ring
  · rw [Int.toNat_of_nonpos (by omega),Int.toNat_of_nonneg (by omega)]
    ring

theorem debit_le (a : Price) (v : ℕ → ℤ) (r e : ℕ) (xs : Bucket)
    (hr : 0 < r) (hp : a.botP = r*10000000) :
    offset r xs*10^26 - (debit a v r e xs:ℤ) ≤ quoteInt a.toTicks v r e xs := by
  have h : (xs.map (fun x => x.2.fixed)).sum * 10^26 -
      (xs.foldr (fun x z => charge a v r e x + z) 0:ℕ) ≤
      (xs.map (costInt a.toTicks v r e)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.foldr_cons,Nat.cast_add]
      linarith only [ih,charge_le a v r e x hr hp]
  simp only [offset,debit,quoteInt,Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,line_eq a r (slope xs) hp]

theorem entry_le (a : FastTable.Pair) (v : ℕ → ℤ) (e : ℕ) (x : Entry)
    (hr : 0 < x.key.count) (h1 : a.one.botP = x.key.count*10000000)
    (h2 : a.two.botP = x.key.count*10000000) :
    (offset x.key.count x.one + offset x.key.count x.two)*10^26 +
    gain a x - (loss a v e x:ℤ) ≤ entryInt a.toEndTicks v e x := by
  have h : x.diff = (x.diff.toNat:ℤ) - neg x.diff := by unfold neg; omega
  simp only [entryInt,Pair.toEndTicks,gain,loss,Nat.add_eq,Nat.mul_eq]
  push_cast
  conv_rhs => rw [h]
  linarith only [debit_le a.one v x.key.count e x.one hr h1,
    debit_le a.two v x.key.count e x.two hr h2]

theorem positive_sound (p : Plan) (e : ℕ) (dual : List ℕ) (v : ℕ → ℤ)
    (l h y : ℕ) (hy : y ≤ TiltFloor.Y)
    (ok : ∀ x ∈ merge p.rows, 0 < x.key.start ∧ 0 < x.key.count)
    (pos : positive p e dual v (fastPair l h y) = true) :
    0 < p.sign e dual v (Scalar.table l h y) := by
  let a := fun x : Entry => fastPair l h y x.key
  have bound (xs : List Entry) (good : ∀ x ∈ xs, 0 < x.key.start ∧ 0 < x.key.count) :
      (xs.map (fun x => offset x.key.count x.one + offset x.key.count x.two)).sum*10^26 +
      (xs.foldr (fun x z => gain (a x) x + z) 0:ℕ) -
      (xs.foldr (fun x z => loss (a x) v e x + z) 0:ℕ) ≤
      (xs.map (fun x => entryInt (Scalar.table l h y x.key) v e x)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := good x (List.mem_cons_self ..)
      have t := entry_le (a x) v e x hx.2 rfl rfl
      have q : (a x).toEndTicks = Scalar.table l h y x.key :=
        fastTable_eq _ _ _ _ hy hx.1 hx.2
      rw [q] at t
      simp only [List.map_cons,List.sum_cons,List.foldr_cons,Nat.cast_add]
      linarith only [t,ih (fun z hz => good z (List.mem_cons_of_mem _ hz))]
  let b := base p + 100*dualInt dual v*10^19
  have diff : b = (b.toNat:ℤ) - neg b := by unfold neg; omega
  simp only [positive,Nat.ble_eq,Nat.add_eq] at pos
  have lt := Int.ofNat_lt.mpr (Nat.lt_of_succ_le pos)
  simp only [Nat.cast_add] at lt
  unfold Plan.sign
  dsimp only [b,base,a] at diff lt ⊢
  linarith only [diff,lt,bound _ ok]

theorem sound (p : Plan) (dual : List ℕ) (e : ℕ) (cs : List Cut)
    (k m n l h c step lo hi : ℕ)
    (test : passed p dual e cs k m n l h c step lo hi = true) :
    Scalar.passed p dual e cs k m n l h c step lo hi = true := by
  simp only [passed,Scalar.passed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    validRange] at test ⊢
  obtain ⟨⟨⟨⟨a,b⟩,ok⟩,u⟩,v⟩ := test
  exact ⟨⟨⟨⟨a,b⟩,ok⟩,positive_sound _ _ _ _ l h l (a.le.trans b) ok u⟩,
    positive_sound _ _ _ _ l h h b ok v⟩

end
end RadiusCollect.Fast
#print axioms RadiusCollect.Fast.sound
