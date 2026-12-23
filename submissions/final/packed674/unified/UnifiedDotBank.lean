import UnifiedDotRuns

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

open Lvm6.KBB Lvm6.Ring32 Lvm6.Ring

private theorem nextFrob (a : Nat) (x : FE2) :
    FE2.sq (frobFE2 a x) = frobFE2 (a+1) x := by
  induction a generalizing x with
  | zero => rfl
  | succ a h => exact h (FE2.sq x)

private def ladder : Nat → Array FE2 → List (Array FE2)
  | 0, _ => []
  | n+1, w => w :: ladder n (w.map FE2.sq)

private theorem ladder_eq (n : Nat) (w : Array FE2) (a i : Nat) (hi : i < n) :
    (ladder n (w.map (frobFE2 a))).getD i #[] = w.map (frobFE2 (a+i)) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (ladder n ((w.map (frobFE2 a)).map FE2.sq)).getD i #[] = _
      rw [Array.map_map,show FE2.sq ∘ frobFE2 a = frobFE2 (a+1) by exact funext (nextFrob a),
        ih _ _ (by omega),show a+1+i = a+(i+1) by omega]

/-- At exponent 97 the first inverse conjugate is k=31. Subsequent
    squarings yield k=30 down to k=1, with k=0 supplied by the input. -/
def conjugates (w : Array FE2) : Fin 32 → Array FE2 :=
  let seq := ladder 31 (w.map (frobFE2 97))
  fun k => if k.val = 0 then w else seq.getD (31-k.val) #[]

theorem conjugates_eq (w : Array FE2) (k : Fin 32) :
    conjugates w k = w.map (invFrobFE2 k.val) := by
  by_cases hk : k.val = 0
  · have h : invFrobFE2 0 = id := by rfl
    simp only [conjugates,hk,↓reduceIte,h,Array.map_id]
  · simp only [conjugates,hk,↓reduceIte]
    rw [ladder_eq _ _ _ _ (by omega)]
    unfold invFrobFE2
    rw [show 97+(31-k.val) = (128-k.val%128)%128 by omega]

abbrev ColFn := Nat → Nat → FE2
abbrev Columns := Fin 32 → ColFn × ColFn

private def laneWeights (w : Array FE2) (c : Nat) : Array FE2 :=
  Array.ofFn (n := 25) fun l =>
    sumRangeFE2 64 fun z => FE2.mulK (w.getD (64*l.val+z) 0) (sigma32FK c z)

def columnSet (claim : KClaimF) : Fin 32 → ColFn :=
  let conj := conjugates claim.weights
  fun k =>
    let w := conj k
    let a := laneWeights w 0
    let b := laneWeights w 1
    let seg := cacheEq ((claim.point.map (invFrobFE2 k.val)).drop 12)
    fun c o => if o < 150 then seg (o/25) *
      (if c = 0 then a else b).getD (o%25) 0 else 0

theorem columnSet_eq (claim : KClaimF) (k : Fin 32) :
    columnSet claim k = coeffCol claim k := by
  simp only [columnSet,conjugates_eq,cacheEq_eq]
  rfl

def bank (sp : KClaimF × KClaimF) : Columns :=
  let bot := columnSet sp.1
  let top := columnSet sp.2
  let cols := Array.ofFn fun k : Fin 32 => (bot k, top k)
  fun k => cols[k.val]'(by simp [cols])

theorem bank_eq (sp : KClaimF × KClaimF) (k : Fin 32) :
    bank sp k = (coeffCol sp.1 k, coeffCol sp.2 k) := by
  simp only [bank,Array.getElem_ofFn,columnSet_eq]

def scaleRuns (col : ColFn) (lo : List FE2) : Nat → FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  fun l => m2B (col 0 l) a + m2B (col 1 l) b

theorem scaleRuns_eq (col : ColFn) (lo : List FE2) : scaleRuns col lo = laneScale col lo := by
  funext l
  simp only [scaleRuns,laneScale,m2B_mul]

def bankWeight (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : List FE2 → FE2 :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun p =>
      let eval := laneFn inputOpt top r ((p.take 21).drop 1)
      let scale := scaleRuns col p
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else physicalF top claim k

def bundleBank (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) (cols : Columns) : FrobBundleF32 :=
  let tK : Fin 32 → FE2 := fun k =>
    if k.1 = 0 then
      adjustedOpt false sp.1 + μ * adjustedOpt true sp.2 + (μ * μ) * o.wEval +
        ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
    else ts.getD (k.1 - 1) 0
  ⟨fun k =>
    let bot := bankWeight (cols k).1 false sp.1 k
    let top := bankWeight (cols k).2 true sp.2 k
    let a := invFrobFE2 k.1 μ
    let b := invFrobFE2 k.1 (μ * μ)
    ⟨fun pt => bot pt + a * top pt + b * planeOpt o.ry k pt, tK k⟩⟩

theorem bundleBank_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (ts : List FE2) :
    bundleBank sp o μ ts (bank sp) = bundleOpt sp o μ ts := by
  simp only [bundleBank,bankWeight,bank_eq,bundleOpt,physicalOpt,scaleRuns_eq,m2B_mul]

def bankPhysical (col : ColFn) (top : Bool) (claim : KClaimF) (k : Fin 32) : DotContext → Projection :=
  if claim.point.length = 15 then
    let r := coeffRow claim k
    fun ctx lo hi vs =>
      let state := stateRuns r lo.tail ctx
      let eval := if top then state else
        let input := inputRuns r lo.tail hi vs ctx
        fun l => if l < 25 then input l else state (l-25)
      let scale := scaleRuns col lo
      sumRangeFE2 150 fun l => m2B (scale l) (eval l)
  else fun _ => projectDot (physicalOpt inputOpt top claim k)

def partBank (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    DotContext → Projection :=
  let b := bankPhysical (cols k).1 false sp.1 k
  let t := bankPhysical (cols k).2 true sp.2 k
  let a := invFrobFE2 k.val μ
  let c := invFrobFE2 k.val (μ * μ)
  let plane := planeDot o.ry k
  fun ctx lo hi vs => b ctx lo hi vs + a * t ctx lo hi vs + c * plane lo hi vs

theorem partBank_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2) (k : Fin 32) :
    partBank (bank sp) sp o μ k = partCache sp o μ k := by
  simp only [partBank,bankPhysical,bank_eq,partCache,physicalCache,
    stateRuns_eq,inputRuns_eq,scaleRuns_eq,m2B_mul]

def dotBank (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partBank cols sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotRunsContext lo.tail hi vs
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotBank_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotBank x sp o μ ts ds (bank sp) lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleBank sp o μ ts (bank sp)) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [bundleBank_eq,← dotShared_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotBank,dotShared,partBank_eq,dotRunsContext_eq]

end Packed674.Unified.Terminal.Grid
