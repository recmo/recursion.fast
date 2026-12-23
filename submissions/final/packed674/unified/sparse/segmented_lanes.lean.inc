/- Preserve the rank-one decomposition: six segment weights and two
   columns of 25 unscaled lanes, for each conjugate and endpoint. -/
structure LaneRow where
  seg : Array FE2
  left : Array FE2
  right : Array FE2
deriving Inhabited

abbrev BankRows := Array LaneRow
abbrev LaneColumns := Fin 32 → LaneRow × LaneRow

def LaneRow.read (r : LaneRow) (c o : Nat) : FE2 :=
  if o < 150 then
    m2B (r.seg.getD (o/25) 0) ((if c = 0 then r.left else r.right).getD (o%25) 0)
  else 0

def laneView (cols : LaneColumns) : Columns := fun k => ((cols k).1.read,(cols k).2.read)

-- Bank output
def lookupBank (data : BankRows × BankRows) : LaneColumns :=
  fun k => (data.1.getD k.val default, data.2.getD k.val default)

private theorem bankRead_eq (claim : KClaimF) (k : Fin 32) :
    ((bankRows claim).getD k.val default).read = coeffCol claim k := by
  funext c o
  simp only [LaneRow.read,row_eq,makeRow_eq,bankLanes_eq,List.map_drop,coeffCol,m2B_mul]
  by_cases ho : o < 150
  · rw [ite_eq_left ho,ite_eq_left ho,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
        dite_eq_left (by omega),Option.getD_some]
    rfl
  · rw [ite_eq_right ho,ite_eq_right ho]

theorem lookupBank_eq (sp : KClaimF × KClaimF) :
    laneView (lookupBank (materializeBank sp)) = bank sp := by
  funext k
  rw [bank_eq]
  simp only [laneView,lookupBank,materializeBank,bankRead_eq]
-- Lane contraction
/-- Blend the two columns once, then apply their 25 coefficients to all six
    segments before weighting the six partial sums. -/
private def laneContract (col : LaneRow) (a b : FE2) (eval : Pages) : FE2 :=
  let complement := decide (a = 1+b)
  let w := prepareGather 25 fun l => blend complement a b (col.left.getD l 0) (col.right.getD l 0)
  sumRangeFE2 6 fun s => m2B (col.seg.getD s 0)
    (sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (eval (j+25*s)))) 0 25)

private theorem laneContract_eq (col : LaneRow) (a b : FE2) (eval : Pages) :
    laneContract col a b eval =
    sumRangeFE2 150 fun l => m2B (m2B (col.read 0 l) a + m2B (col.read 1 l) b) (eval l) := by
  have help (f : Nat → FE2) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  have get (f : Nat → FE2) (j : Nat) (hj : j < 25) :
      (prepareGather 25 f).getD j gf0 = prepareGatherFactor (f j) := by
    rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]
  simp only [laneContract,sumRangeFE2_eq,sumU_eq,Nat.sub_zero,← List.range_eq_range',help,m2B_mul]
  conv_rhs => rw [show 150 = 25*6 by decide,sum_range_mulW]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have := mem_range.mp hs
  rw [get _ _ h,multiplyGatherFactors_eq,fin_m2U_eq,blend_eq]
  simp only [LaneRow.read,ite_eq_left (show j+25*s < 150 by omega),
    show (j+25*s)%25 = j by omega,show (j+25*s)/25 = s by omega,one_ne_zero,↓reduceIte,m2B_mul]
  ring

def lanes (col : LaneRow) (lo : List FE2) (state : Pages) (first : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let eval := match first with
    | none => state
    | some bottom => fun l => if l < 25 then bottom l else state (l-25)
  laneContract col a b eval

private theorem lanes_eq (col : LaneRow) (lo : List FE2) (state : Pages) (first : Option Pages) :
    lanes col lo state first =
      let eval := match first with
        | none => state
        | some bottom => fun l => if l < 25 then bottom l else state (l-25)
      sumRangeFE2 150 fun l => m2B (scaleRuns col.read lo l) (eval l) := by
  simp only [lanes,laneContract_eq,scaleRuns]
