import SparseFusion

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def pageRead (ctx : DotContext) : Read → FE2
  | .tap i => m2B (ctx.low i) (ctx.page (i/128))
  | .const _ => 0
  | .add a b => pageRead ctx a + pageRead ctx b

theorem pageRead_eq (lo hi : List FE2) (vs : Array FE2) (r : Read) :
    pageRead (dotRunsContext lo hi vs) r = readDot lo hi vs r := by
  induction r with
  | tap i => simp only [pageRead,readDot,dotRunsContext_eq,dotContext_eq,gather,m2B_mul]
  | const _ => rfl
  | add a b ha hb => rw [pageRead,readDot,ha,hb]

theorem Fuses.read (low : Pages) (r : Read) : Fuses (fun p => pageRead ⟨low,p⟩ r) := by
  induction r with
  | tap i => simp only [pageRead,m2B_mul]; exact scale _ (cell _)
  | const _ => exact zero
  | add a b ha hb => exact add ha hb

def prepPages (ctx : DotContext) : Prepared :=
  ⟨ctx,prepareGather 3000 ctx.page,prepareGather 128 ctx.low⟩

def inputPages (r : List FE2) (g : Prepared) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := cacheEq (r.drop 7)
  let w := splitEq r
  let sig := sigCache w g.ctx
  let msg := messageGather u v g.ctx g.digits
  let cont := continueRuns u v g.ctx
  let tails := suffixGather w g.ctx
  fun l =>
    let a := yAddr 0 l - 1
    cont a - m2B (w 0) (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails a +
      if l < 17 then
        msg l +
          sumRangeFE2 4 (fun i => m2B (w (2048+i)) (pageRead g.ctx (messageRead (2048+i) l))) +
          sig l
      else 0

theorem inputPages_eq (r lo hi : List FE2) (vs : Array FE2) :
    inputPages r (prepared lo hi vs) = inputPrepared r lo hi vs (prepared lo hi vs) := by
  simp only [inputPages,inputPrepared,prepared,pageRead_eq]

theorem Fuses.suffix (w low : Pages) (a : Nat) :
    Fuses (fun p => suffixGather w ⟨low,p⟩ a) := by
  simp only [suffixGather,m2B_mul]
  exact add (add (scale _ (cell _)) (scale _ (cell _))) (scale _ (cell _))

theorem Fuses.input (r : List FE2) (low : Pages) (l : Nat) :
    Fuses (fun p => inputPages r (prepPages ⟨low,p⟩) l) := by
  have hm (u v p : Pages) : messageGather u v ⟨low,p⟩ (prepareGather 128 low) l =
      messageRuns u v ⟨low,p⟩ (streamBase+l) := messageGather_eq u v ⟨low,p⟩ l
  simp only [inputPages,prepPages,hm,continueRuns_eq,messageRuns_eq,m2B_mul]
  refine add (add (sub (stride _ _ _ _ _ _) (scale _ (scale _ (cell _)))) (suffix _ _ _)) ?_
  by_cases h : l < 17
  · simp only [h,↓reduceIte]
    refine add (add (stride _ _ _ _ _ _) ?_) (sig _ _ _)
    exact run _ (fun i p => splitEq r (2048+i) * pageRead ⟨low,p⟩ (messageRead (2048+i) l))
      (fun i => scale _ (read _ _))
  · simp only [h,↓reduceIte]; exact zero

def physicalPages (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) :
    Prepared → List FE2 → FE2 :=
  let r := coeffRow claim k
  fun ctx lo =>
    let state := stateGather r lo.tail ctx.ctx ctx.rows
    let eval := if top then state else
      let input := inputPages r ctx
      fun l => if l < 25 then input l else state (l-25)
    let scale := scaleRuns col lo
    sumRangeFE2 150 fun l => m2B (scale l) (eval l)

theorem physicalPages_eq (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (lo hi : List FE2) (vs : Array FE2) (h : c.point.length = 15) :
    physicalPages col top c k (prepared lo.tail hi vs) lo =
      physicalPrepared col top c k (prepared lo.tail hi vs) lo hi vs := by
  simp only [physicalPages,physicalPrepared,h,↓reduceIte,inputPages_eq]

theorem Fuses.physical (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (lo : List FE2) (low : Pages) :
    Fuses (fun p => physicalPages col top c k (prepPages ⟨low,p⟩) lo) := by
  let r := coeffRow c k
  let eval := fun l (p : Pages) => if top then stateRuns r lo.tail ⟨low,p⟩ l else
    if l < 25 then inputPages r (prepPages ⟨low,p⟩) l else stateRuns r lo.tail ⟨low,p⟩ (l-25)
  have he (l : Nat) : Fuses (eval l) := by
    cases top
    · by_cases h : l < 25
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]; exact input _ _ _
      · simp only [eval,h,Bool.false_eq_true,↓reduceIte]; exact state _ _ _ _
    · exact state _ _ _ _
  have hs (r : List FE2) (p : Pages) :
      stateGather r lo.tail ⟨low,p⟩ (prepareGather 3000 p) = stateRuns r lo.tail ⟨low,p⟩ :=
    stateGather_eq r lo.tail ⟨low,p⟩
  simp only [physicalPages,prepPages,hs,m2B_mul,ite_apply]
  exact run _ (fun l p => scaleRuns col lo l * eval l p) (fun l => scale _ (he l))

end Packed674.Unified.Terminal.Grid
