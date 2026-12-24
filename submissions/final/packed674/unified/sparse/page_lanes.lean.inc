/-- Each state row is a pair of contributions. The second can be
    nonzero only where a 20-word lane crosses the 128-word boundary. -/
private def compressed (s : State) :=
  prepareGather 32 fun j => (s.rows.getD j (0,0)).1

/-- Contract consecutive weights sharing a high page. A block covers
    rows from `base+j` to the earlier of the next page and the end
    of this 25-lane segment. Only the last row can have a second part.
    Six iterations cover the segment at every possible starting offset. -/
private def regroup (s : State) (w d : Array GatherFactor) (base : Nat) :
    Nat → Nat → FE2
  | 0, _ => 0
  | n+1, j =>
    if j < 25 then
      let l := base + j
      let q := 5*l/32
      let stop := min 25 ((32*q+36)/5-base)
      let off := stop-1
      let head := m2B (s.high q) (dotGFArr w d j (l%32) (stop-j))
      let z := (s.rows.getD ((base+off)%32) (0,0)).2
      let part := if z = 0 then head else
        head + m2B (s.high (q+1)) (multiplyGatherFactors (w.getD off gf0) (prepareGatherFactor z)).fin
      part + regroup s w d base n stop
    else 0

private def fastSeg (s : State) (col : LaneRow) (lo : List FE2) (input : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let d := compressed s
  let comp := decide (a = 1+b)
  let w := prepareGather 25 fun l =>
    let x := col.left.getD l 0
    let y := col.right.getD l 0
    if comp then x + m2B (x+y) b else m2B x a + m2B y b
  sumRangeFE2 6 fun t =>
    let v := match input with
      | none => regroup s w d (25*t) 6 0
      | some first => if t = 0 then
          sumU (fun j => multiplyGatherFactors (w.getD j gf0) (prepareGatherFactor (first j))) 0 25
        else regroup s w d (25*(t-1)) 6 0
    m2B (col.seg.getD t 0) v


private def Tails (s : State) : Prop :=
  ∀ i < 32, 5*i%32 < 28 → (s.rows.getD i (0,0)).2 = 0

private theorem wGet (f : Pages) {j : Nat} (hj : j < 25) :
    (prepareGather 25 f).getD j gf0 = prepareGatherFactor (f j) := by
  rw [prepareGather_eq_ofFn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hj,Option.getD_some]

private theorem regroup_eq (s : State) (hs : Tails s) (f : Pages) (base n j : Nat)
    (bound : j < 25 → 5*(base+24)/32 < 5*(base+j)/32+n) :
    regroup s (prepareGather 25 f) (compressed s) base n j =
      ∑ i ∈ range (25-j), f (j+i) * Periodic.fastRow s.rows s.high (base+(j+i)) := by
  induction n generalizing j with
  | zero =>
    have : 25-j=0 := by omega
    simp [regroup,this]
  | succ n ih =>
    rw [regroup]
    split
    next hj =>
      let q := 5*(base+j)/32
      let stop := min 25 ((32*q+36)/5-base)
      have js : j < stop := by unfold stop q; omega
      have sl : stop ≤ 25 := min_le_left _ _
      have same : 5*(base+(stop-1))/32 = 5*(base+j)/32 := by unfold stop q at *; omega
      have coarse (k : Nat) : 5*k/32/5 = k/32 := by
        rw [Nat.div_div_eq_div_mul,show 32*5=5*32 by decide,Nat.mul_div_mul_left _ _ (by decide : 0 < 5)]
      have big := congrArg (· / 5) same
      rw [coarse,coarse] at big
      have len : (base+j)%32 + (stop-j) ≤ 32 := by omega
      have bn : stop < 25 → 5*(base+24)/32 < 5*(base+stop)/32+n := by unfold stop q; omega
      let F := fun i => f i * Periodic.fastRow s.rows s.high (base+i)
      have part : (∑ i ∈ range (25-j), F (j+i)) =
          (∑ i ∈ range (stop-j), F (j+i)) + ∑ i ∈ range (25-stop), F (stop+i) := by
        rw [show 25-j = (stop-j)+(25-stop) by omega,sum_range_add]
        simp only [← Nat.add_assoc,show j+(stop-j) = stop by omega]
      dsimp only
      rw [ih stop bn,part]
      apply congrArg (· + _)
      rw [compressed,gather_sum _ _ _ _ _ _ _ (by omega) len]
      let z := (s.rows.getD ((base+(stop-1))%32) (0,0)).2
      have E : ∀ i < stop-j, F (j+i) =
          s.high q * (f (j+i) * (s.rows.getD ((base+j)%32+i) (0,0)).1) +
          s.high (q+1) * (f (j+i) * (s.rows.getD ((base+(j+i))%32) (0,0)).2) := by
        intro i hi
        have hq : 20*(base+(j+i))/128 = q := by unfold stop q at *; omega
        have hx : (base+(j+i))%32=(base+j)%32+i := by omega
        unfold F
        rw [Periodic.fastRow_eq,Periodic.row]
        simp only [hq,hx,m2B_mul]; simp only [mul_add]; ac_rfl
      rw [sum_congr rfl (fun i hi => E i (mem_range.mp hi)),sum_add_distrib,← mul_sum,← mul_sum]
      have last : ∑ i ∈ range (stop-j), f (j+i) * (s.rows.getD ((base+(j+i))%32) (0,0)).2 =
          f (stop-1) * z := by
        rw [sum_eq_single_of_mem (stop-j-1) (mem_range.mpr (by omega))]
        · rw [show j+(stop-j-1)=stop-1 by omega]
        · intro i hi hne
          have := mem_range.mp hi
          have hnext : i+1 < stop-j := by omega
          have hco : 5*(base+(j+i)+1)/32 = 5*(base+(j+i))/32 := by
            refine le_antisymm ?_ (Nat.div_le_div_right (by omega))
            exact (Nat.div_le_div_right (by omega : 5*(base+(j+i)+1) ≤ 5*(base+(stop-1)))).trans
              (same.le.trans (Nat.div_le_div_right (by omega)))
          have hc : 5 * ((base+(j+i))%32) % 32 < 28 := by
            rw [Nat.mul_mod, Nat.mod_mod,← Nat.mul_mod]
            unfold stop q at *; omega
          rw [hs _ (by omega) hc,mul_zero]
      rw [last,wGet f (j:=stop-1) (by omega),multiplyGatherFactors_eq,fin_m2U_eq]
      simp only [m2B_mul]
      split
      · rename_i h; change z = 0 at h; rw [h,mul_zero,mul_zero,add_zero]
      · rfl
    next hj =>
      simp [show 25-j=0 by omega]


private theorem lane_sum (f v : Pages) :
    sumU (fun j => multiplyGatherFactors ((prepareGather 25 f).getD j gf0) (prepareGatherFactor (v j))) 0 25 =
      ∑ i ∈ range 25, f i * v i := by
  have help (p : Nat → FE2) (n : Nat) : ((List.range n).map p).sum = ∑ i ∈ range n, p i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  rw [sumU_eq,Nat.sub_zero,← List.range_eq_range',help]
  refine sum_congr rfl fun i hi => ?_
  rw [wGet f (mem_range.mp hi),multiplyGatherFactors_eq,fin_m2U_eq]

private theorem fastSeg_eq (s : State) (hs : Tails s) (col : LaneRow) (lo : List FE2)
    (first : Option Pages) (r : List FE2) (g : Prepared) :
    fastSeg s col lo first = lanes col lo (s.get r lo.tail g) first := by
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let f := fun l =>
    let x := col.left.getD l 0
    let y := col.right.getD l 0
    if decide (a = 1+b) then x + m2B (x+y) b else m2B x a + m2B y b
  let eval := match first with
    | none => s.get r lo.tail g
    | some bottom => fun l => if l < 25 then bottom l else s.get r lo.tail g (l-25)
  have rg (base : Nat) : regroup s (prepareGather 25 f) (compressed s) base 6 0 =
      ∑ i ∈ range 25, f i * Periodic.fastRow s.rows s.high (base+i) := by
    simpa only [Nat.zero_add,Nat.sub_zero] using regroup_eq s hs f base 6 0 (by omega)
  change _ = sumRangeFE2 6 (fun t => m2B (col.seg.getD t 0)
    (sumU (fun j => multiplyGatherFactors ((prepareGather 25 f).getD j gf0)
      (prepareGatherFactor (eval (j+25*t)))) 0 25))
  rw [fastSeg,sumRangeFE2_eq,sumRangeFE2_eq]
  refine sum_congr rfl fun t ht => ?_
  dsimp only
  apply congrArg (m2B _)
  rw [lane_sum f (fun j => eval (j+25*t))]
  have := mem_range.mp ht
  cases first with
  | none =>
    rw [rg]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [eval,State.get,ite_eq_left (show 25*t+i < 150 by omega),Nat.add_comm i (25*t)]
  | some bottom =>
    by_cases hz : t = 0
    · subst t
      simp only [ite_true,Nat.mul_zero,Nat.add_zero]
      rw [lane_sum f bottom]
      refine sum_congr rfl fun i hi => ?_
      simp only [eval,ite_eq_left (mem_range.mp hi)]
    · simp only [ite_eq_right hz]
      rw [rg]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      simp only [eval,ite_eq_right (show ¬ i+25*t < 25 by omega),State.get,
        ite_eq_left (show 25*(t-1)+i < 150 by omega),show i+25*t-25=25*(t-1)+i by omega]

private theorem stateTails (x : Endpoint) (h : 2 ≤ (x.point.drop 7).length)
    (lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : Tails (x.state lo ctx b) := by
  intro i hi ht
  simp only [Endpoint.state,ite_eq_left h,Periodic.blockRows,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,Option.getD_some,
    show min 5 (32-(5*i%32)) = 5 by omega,↓reduceIte]

def Endpoint.runByPage (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  if 2 ≤ (x.point.drop 7).length then
    fastSeg (x.state lo.tail g.ctx b) col lo (if x.top then none else
      let row := if (x.point.take 7).length = 7 then
          Carry.buildRows d x.point lo.tail g.ctx x.digit x.page
        else input x.point lo.tail g.ctx g.digits
      some (row.get g pads))
  else x.run col g lo b pads d

theorem Endpoint.runByPage_eq (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :
    x.runByPage col g lo b pads d = x.run col g lo b pads d := by
  unfold Endpoint.runByPage
  split
  next h => exact fastSeg_eq _ (stateTails _ h _ _ _) _ _ _ x.point g
  · rfl
