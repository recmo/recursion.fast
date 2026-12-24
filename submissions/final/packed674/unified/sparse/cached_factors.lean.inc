/- Pair identity coefficients in characteristic two. Once either list
   ends each remaining digit contributes one, unless both are empty. -/
def digitPair : Nat → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | _+1, [], [] => 0
  | n+1, [], _::p => digitPair n [] p
  | n+1, _::r, [] => digitPair n r []
  | n+1, x::r, y::p => m2B (1+x+y) (digitPair n r p)

theorem digitPair_eq (n : Nat) (r p : List FE2) :
    digitPair n r p = lowPair id n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    cases r <;> cases p <;>
      simp [digitPair,lowPair,ih,eqAtF_succ,m2B_mul,CharTwo.add_self_eq_zero]
    all_goals
      ring_nf
      simp [show (2 : FE2) = 0 by simpa using CharP.cast_eq_zero FE2 2]

-- Fixed plane
/- Exactly the thirteen slots [32,45) contribute to every fixed plane.
   Generate their conjugates together before constructing the 32 parts. -/
def planeWeight (row : Array FE2) :=
  sumRangeFE2 13 fun i => m2B (row.getD i 0) (FE2.ofK (tau32FK.getD i 0))

theorem planeWeight_eq (r : List FE2) (k : Fin 32) :
    planeWeight (Array.ofFn fun i : Fin 13 => invFrobFE2 k.val (eqAtFB r (32+i.val))) =
      sumRangeFE2 128 (planePage k r) := by
  have before : ∑ i ∈ range 32, planePage k r i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [planePage,dite_eq_right (by omega)]
  have after : ∑ i ∈ range 83, planePage k r (32+(13+i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [planePage,dite_eq_right (by omega)]
  rw [planeWeight,sumRangeFE2_eq,sumRangeFE2_eq,show 128 = 32+(13+83) by decide,
    sum_range_add,sum_range_add,before,after,zero_add,add_zero]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left h,Option.getD_some,
    planePage,dite_eq_left (by omega),m2B_mul]
  simp only [tau32FE2,Nat.add_sub_cancel_left]
