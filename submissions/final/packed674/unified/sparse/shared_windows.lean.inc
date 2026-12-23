/-- Precompute the strided stream window and the final plane once per
    evaluation point. All conjugates use exactly the same two arrays. -/
structure Shared where
  stream : Array GatherFactor
  plane : Array GatherFactor

def shared (ctx : DotContext) : Shared :=
  ⟨prepareGather 288 (fun i => ctx.page (streamBase/128+i/16+17*(i%16))),
   prepareGather 64 (fun i => ctx.page (8128+i))⟩

def messageDots (d : Shared) (v : Pages) : Array FE2 :=
  let w := prepareGather 16 v
  Array.ofFn fun q : Fin 18 => dotGFArr w d.stream 0 (16*q.val) 16

private theorem messageDots_eq (ctx : DotContext) (v : Pages) :
    messageDots (shared ctx) v = Array.ofFn fun q : Fin 18 =>
      sumRangeFE2 16 fun i => m2B (v i) (ctx.page (streamBase/128+q.val+17*i)) := by
  unfold messageDots shared
  dsimp only
  refine congrArg Array.ofFn (funext fun q => ?_)
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by omega),sumRangeFE2_eq]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [Nat.zero_add,show (16*q.val+i)/16 = q.val by omega,
    show (16*q.val+i)%16 = i by omega,m2B_mul]

def planeWeights (w : Array FE2) := prepareGather 64 fun i => w.getD i 0

private theorem planeDot_eq (ctx : DotContext) (w : Array FE2) :
    dotGFArr (planeWeights w) (shared ctx).plane 0 0 64 =
      sumRangeFE2 64 (fun i => m2B (w.getD i 0) (ctx.page (8128+i))) := by
  rw [planeWeights,shared,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
  simp only [Nat.zero_add,sumRangeFE2_eq,m2B_mul]

def fastMessage (r lo : List FE2) (v : Pages) (ctx : DotContext) (d : Shared) : Built Pages :=
  let full := fun l => messageRuns (eqAtFB r) v ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ lo.length then
    let p := messageDots d v
    let t := inner (eqTable (r.drop 4)).read (eqTable (lo.drop 4)).read p
    let h := windows 16 1 (eqTable (r.take 4)).read (eqTable (lo.take 4)).read t
    ⟨fun l => if l < 17 then h.getD l 0 else full l⟩
  else ⟨full⟩

private theorem fastMessage_eq (r lo : List FE2) (v : Pages) (ctx : DotContext) :
    (fastMessage r lo v ctx (shared ctx)).read = (message r lo v ctx).read := by
  funext l
  unfold fastMessage message
  by_cases h : 4 ≤ r.length ∧ 4 ≤ lo.length
  · simp only [ite_eq_left h]
    by_cases hl : l < 17
    · simp only [ite_eq_left hl,messageDots_eq,inner_eq,windows_eq 16 1 (Or.inr rfl) _ _ _ _ hl,
        Strides.useCore,Nat.one_mul]
    · simp only [ite_eq_right hl]
  · simp only [ite_eq_right h]
