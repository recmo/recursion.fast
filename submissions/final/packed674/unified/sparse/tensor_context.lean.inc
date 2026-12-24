/- Cache only the page ranges used repeatedly. The general evaluation
   stays available outside all three ranges. -/
def memo (f : Pages) : Built Pages :=
  let states := Array.ofFn fun i : Fin 512 => f (2496+i.val)
  let typed := Array.ofFn fun i : Fin 640 => f (5248+i.val)
  let stream := Array.ofFn fun i : Fin 768 => f (7424+i.val)
  ⟨fun j =>
    let i := j%8192
    if h : 7424 ≤ i ∧ i < 8192 then stream[i-7424]'(by simp [stream];omega)
    else if h : 2496 ≤ i ∧ i < 3008 then states[i-2496]'(by simp [states];omega)
    else if h : 5248 ≤ i ∧ i < 5888 then typed[i-5248]'(by simp [typed];omega)
    else f i⟩

private theorem memo_eq (f : Pages) : (memo f).read = fun j => f (j%8192) := by
  funext i
  simp only [memo,Array.getElem_ofFn]
  split_ifs <;> exact congrArg f (by omega)

def makeContext (lo : List FE2) (vs : Array FE2) (high : Pages) : DotContext :=
  let pages := memo fun i =>
    let k := SparsePages.move SparsePages.dst 32 i
    m2B (high (k/128)) (vs.getD (k%128) 0)
  ⟨(eqTable lo).read,pages.read⟩

-- Rectangle
/- The first seventeen typed pages preserve the low seven address bits.
   Their table therefore contracts against the digit weights just once. -/
def Rect (ctx : DotContext) (b : Periodic.Basis) : Prop :=
  ∀ q < 17, ∀ i < 128, ctx.page (3072+(i+128*q)) = b.digit i * b.high (24+q)

private theorem rect (lo hi : List FE2) (vs : Array FE2) :
    Rect (compact (sparseContext lo hi vs)).ctx (Periodic.basis (eqAtFB hi) vs) := by
  intro q hq i hi'
  simp only [compact,sparseContext_eq,sparsePage,pageDot,Periodic.basis]
  have move : SparsePages.move SparsePages.dst 32 ((3072+(i+128*q))%8192) =
      128*(SparsePages.dst (4*(24+q))/4)+i := by
    unfold SparsePages.move SparsePages.dst SparsePages.packed SparsePages.transpose
    simp (disch := omega) only [ite_eq_right,ite_eq_left]
    omega
  rw [move,Nat.mul_add_div (by decide : 0 < 128),Nat.div_eq_of_lt hi',Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi',mul_comm]

def prefixRun (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) (v t : Pages) :=
  if ((r.drop 7).take 7).length = 7 then
    let d := sumRangeFE2 128 fun i => m2B (v i) (b.digit i)
    let h := sumRangeFE2 17 fun j => m2B (t j) (b.high (24+j))
    m2B (lowPair id 7 r lo) (m2B d h)
  else pairCache r lo ctx 0 (24*page) (17*page)

private theorem prefixRun_eq (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis)
    (h : Rect ctx b) :
    prefixRun r lo ctx b (eqAtFB ((r.drop 7).take 7)) (eqAtFB ((r.drop 7).drop 7)) =
      pairCache r lo ctx 0 (24*page) (17*page) := by
  unfold prefixRun
  split
  next hr =>
    unfold pairCache
    dsimp only
    rw [ite_eq_left (by decide : 0%128=0 ∧ (24*page)%128=0)]
    simp only [show 17*page%128 = 0 by decide,show 17*page/128 = 128*17 by decide,
      show 24*page/128 = 3072 by decide, Nat.zero_div,Nat.zero_add,splitEq,cacheEq_eq,
      hr,show (2 : Nat)^7 = 128 by rfl,m2B_mul,sumRangeFE2_eq,range_zero,sum_empty,add_zero]
    rw [sum_range_mulW 128 17]
    refine congrArg (lowPair id 7 r lo * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have iq := mem_range.mp hi
    rw [h q (mem_range.mp hq) i iq,Stripes.eq_period _ hr (i+128*q),
      show (i+128*q)%128 = i by omega,show (i+128*q)/128 = q by omega]
    ac_rfl
  · rfl
