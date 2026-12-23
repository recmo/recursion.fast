import SparseSignBand

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

namespace Tables

/-- Returning a record separates construction of the tables from their
    application. A partially applied function alone recomputes its lets
    under the final argument in the generated verifier. -/
structure Built (α : Type) where
  read : α

def eqTable (p : List FE2) : Built Pages :=
  if p.length ≤ 7 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩

theorem eqTable_eq (p : List FE2) : (eqTable p).read = cacheEq p := by
  unfold eqTable cacheEq
  split <;> rfl

def makeContext (lo : List FE2) (vs : Array FE2) (high : Pages) : DotContext :=
  let pages := Array.ofFn fun i : Fin 8192 =>
    let k := SparsePages.move SparsePages.dst 32 i.val
    m2B (high (k/128)) (vs.getD (k%128) 0)
  ⟨(eqTable lo).read,fun j => pages[j%8192]'(by simp [pages,Nat.mod_lt _ (by decide : 0 < 8192)])⟩

def context (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  makeContext lo vs (eqTable hi).read

theorem context_eq (lo hi : List FE2) (vs : Array FE2) :
    context lo hi vs = sparseContext lo hi vs := by
  simp only [context,makeContext,eqTable_eq,cacheEq_eq,sparseContext_eq,
    Array.getElem_ofFn,m2B_mul]
  rfl

structure State where
  rows : Array (FE2 × FE2)
  high : Pages

def stateRows (p : List FE2) (b : Periodic.Basis) (low tail : FE2) :=
  if 2 ≤ p.length then
    Periodic.blockRows (eqTable (p.take 2)).read (eqTable (p.drop 2)).read b low tail
  else Periodic.scaled (prepareGather 20 (eqTable p).read) b low tail

private theorem stateRows_eq (p : List FE2) (b : Periodic.Basis) (low tail : FE2) :
    stateRows p b low tail = Periodic.scaled (prepareGather 20 (cacheEq p)) b low tail := by
  simp only [stateRows,eqTable_eq,cacheEq_eq]
  split
  next h => exact Periodic.blockRows_eq p h b low tail
  · rfl

def makeState (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : State :=
  let v := (eqTable (r.drop 7)).read
  let tail := m2B (sumRangeFE2 9 (fun j => v (20+j))) (ctx.low 127)
  ⟨stateRows (r.drop 7) b (lowPair id 7 r lo) tail,b.high⟩

private theorem lastRows (r : List FE2) :
    sumRangeFE2 9 (fun j => (eqTable (r.drop 7)).read (20+j)) = repeated r := by
  simp only [eqTable_eq,cacheEq_eq,repeated]

def State.get (s : State) (r lo : List FE2) (g : Prepared) (l : Nat) :=
  if l < 150 then
    Periodic.fastRow s.rows s.high l
  else stateRuns r lo g.ctx l

theorem state_eq (r lo : List FE2) (g : Prepared) (b : Periodic.Basis)
    (hb : Periodic.Supports b g.ctx) :
    (makeState r lo g.ctx b).get r lo g = stateRuns r lo g.ctx := by
  funext l
  by_cases h : l < 150
  · simp only [makeState,State.get,h,↓reduceIte,↓lastRows,stateRows_eq,Periodic.scaled_eq b g.ctx hb _ _ _ l h,
      Periodic.row_eq b g.ctx hb _ _ h,
      stateRuns,sumRangeFE2_eq,m2B_mul]
  · simp only [State.get,h,↓reduceIte]

def compact (ctx : DotContext) : Prepared := ⟨ctx,Strides.band ctx,prepareGather 128 ctx.low⟩

def message (r lo : List FE2) (v : Pages) (ctx : DotContext) : Built Pages :=
  let full := fun l => messageRuns (eqAtFB r) v ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ lo.length then
    let p := Array.ofFn fun q : Fin 18 =>
      sumRangeFE2 16 fun t => m2B (v t) (ctx.page (streamBase/128+q.val+17*t))
    let t := Strides.core (eqTable (r.drop 4)).read (eqTable (lo.drop 4)).read p
    let a := (eqTable (r.take 4)).read
    let b := (eqTable (lo.take 4)).read
    ⟨fun l => if l < 17 then Strides.useCore a b t l else full l⟩
  else ⟨full⟩

theorem message_eq (r lo : List FE2) (v : Pages) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    (message r lo v ctx).read =
      messageGather (cacheEq r) v ctx (prepareGather 128 ctx.low) := by
  funext l
  rw [messageGather_eq,cacheEq_eq]
  unfold message
  by_cases hp : 4 ≤ r.length ∧ 4 ≤ lo.length
  · rw [ite_eq_left hp]
    simp only [eqTable_eq,cacheEq_eq]
    by_cases hl : l < 17
    · rw [ite_eq_left hl,Strides.useCore_eq r lo hp.1 hp.2 _ _ hl]
      simp only [messageRuns,h]
    · rw [ite_eq_right hl]
  · rw [ite_eq_right hp]

/-- Materialize the four end-of-stream reads before traversing the conjugates.
    The original function handles arbitrary out-of-range indices. -/
def padRows (ctx : DotContext) : Built (Nat → Nat → FE2) :=
  let f := fun l i => pageRead ctx (messageRead (2048+i) l)
  let a := Array.ofFn fun l : Fin 17 => Array.ofFn fun i : Fin 4 => f l.val i.val
  ⟨fun l i => if h : l < 17 ∧ i < 4 then
    (a[l]'(by simpa only [a,Array.size_ofFn] using h.1))[i]'(by
      simpa only [a,Array.getElem_ofFn,Array.size_ofFn] using h.2)
    else f l i⟩

theorem padRows_eq (ctx : DotContext) :
    (padRows ctx).read = fun l i => pageRead ctx (messageRead (2048+i) l) := by
  funext l i
  simp only [padRows,Array.getElem_ofFn,dite_eq_ite,ite_self]

def padWords (w : Pages) : Built Pages :=
  let a := Array.ofFn fun i : Fin 4 => w (2048+i.val)
  ⟨fun i => if h : i < 4 then a[i]'(by simpa only [a,Array.size_ofFn] using h) else w (2048+i)⟩

theorem padWords_eq (w : Pages) :
    (padWords w).read = fun i => w (2048+i) := by
  funext i
  simp only [padWords,Array.getElem_ofFn,dite_eq_ite,ite_self]

def fourTerms (f : Nat → FE2) : FE2 := f 0 + f 1 + f 2 + f 3

theorem fourTerms_eq (f : Nat → FE2) : fourTerms f = ∑ q : Fin 4, f q.val := by
  rw [Fin.sum_univ_eq_sum_range]
  simp [fourTerms,sum_range_succ]

structure Input where
  w0 : FE2
  v : Pages
  pad : Pages
  sig : Array FE2
  msg : Pages
  weights : Array GatherFactor
  c0 : FE2
  c1 : FE2
  v0 : FE2
  v1 : FE2
  v2 : FE2

def makeInput (digits : Array GatherFactor) (msg u v : Pages) (n : Nat) (ctx : DotContext) : Input :=
  let w := fun i => m2B (u i) (v (i/n))
  let row := prepareGather 128 u
  let sig := Strides.sigBand u v ctx.low row digits n
  let c := m2B (u 0) (ctx.low 127)
  let d := dotGFArr row digits 1 0 127
  ⟨w 0,v,(padWords w).read,sig,msg,Strides.weights v c d,c,d,m2B (w 2048) (ctx.low 127),
    sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
    sumRangeFE2 31 (fun i => m2B (w (2452+i)) (ctx.low (19+i)))⟩

def input (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) : Input :=
  let u := (eqTable (r.take 7)).read
  let v := (eqTable (r.drop 7)).read
  let n := 2^(r.take 7).length
  makeInput digits (message (r.take 7) lo v ctx).read u v n ctx

def Input.get (x : Input) (g : Prepared) (pads : Nat → Nat → FE2) (l : Nat) : FE2 :=
  let a := yAddr 0 l - 1
  let cont := Strides.cont x.weights g.rows x.v g.ctx x.c0 x.c1 (a/128)
  let tails := m2B x.v0 (g.ctx.page (a/128+16)) + m2B x.v1 (g.ctx.page (a/128+17)) +
    m2B x.v2 (g.ctx.page (a/128+20))
  cont - m2B x.w0 (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails +
    if l < 17 then
      let sig := fourTerms fun q => m2B (x.sig.getD q 0) (g.ctx.page (7936+4*l+q))
      x.msg l + sumRangeFE2 4 (fun i => m2B (x.pad i) (pads l i)) +
        sig
    else 0

theorem input_eq (r lo : List FE2) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    (input r lo ctx (compact ctx).digits).get (compact ctx) (padRows ctx).read = inputPages r (compact ctx) := by
  funext l
  simp only [input,eqTable_eq,message_eq _ _ _ _ h,makeInput,Input.get,inputPages,compact,padRows_eq,padWords_eq,fourTerms_eq,
    Strides.sigBand_eq,Strides.cont_eq,splitEq,continueRuns,suffixGather,sigCache,Stripes.slice_eq,
    Strides.bucket0,Strides.bucket1,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,Fin.isLt,dite_true,Option.getD_some,Array.getElem_ofFn]
  simp only [m2B_mul]

/-- For nonempty low points the two coefficients are complementary.
    Keep the general formula for all other cases. -/
@[inline] private def blend (complement : Bool) (a b x y : FE2) : FE2 :=
  if complement then x + m2B (x+y) b else m2B x a + m2B y b

private theorem blend_eq (a b x y : FE2) :
    blend (decide (a = 1+b)) a b x y = m2B x a + m2B y b := by
  simp only [blend,decide_eq_true_eq]
  split
  next h => simp only [h,m2B_mul,mul_add,add_mul,mul_one,add_assoc]
  · rfl

def lanes (col : ColFn) (lo : List FE2) (state : Pages) (first : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let complement := decide (a = 1+b)
  let eval := match first with
    | none => state
    | some bottom => fun l => if l < 25 then bottom l else state (l-25)
  sumU (fun l => m2U (blend complement a b (col 0 l) (col 1 l)) (eval l)) 0 150

private theorem lanes_eq (col : ColFn) (lo : List FE2) (state : Pages) (first : Option Pages) :
    lanes col lo state first =
      let eval := match first with
        | none => state
        | some bottom => fun l => if l < 25 then bottom l else state (l-25)
      sumRangeFE2 150 fun l => m2B (scaleRuns col lo l) (eval l) := by
  have help (f : Nat → FE2) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  simp only [lanes,sumU_eq,Nat.sub_zero,← List.range_eq_range',help,fin_m2U_eq,
    blend_eq,scaleRuns,sumRangeFE2_eq,m2B_mul]

def physical (col : ColFn) (top : Bool) (r : List FE2) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) :=
  let state := (makeState r lo.tail g.ctx b).get r lo.tail g
  lanes col lo state (if top then none else some ((input r lo.tail g.ctx g.digits).get g pads))

theorem physical_eq (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis) (hb : Periodic.Supports b ctx) (hl : ctx.low = eqAtFB lo.tail) :
    physical col top (coeffRow c k) (compact ctx) lo b (padRows ctx).read =
      physicalPages col top c k (prepPages ctx) lo := by
  have he (r : List FE2) : inputPages r (compact ctx) = inputPages r (prepPages ctx) := rfl
  have hs (r : List FE2) :
      (makeState r lo.tail (compact ctx).ctx b).get r lo.tail (compact ctx) =
      stateGather r lo.tail (prepPages ctx).ctx (prepPages ctx).rows :=
    (state_eq r lo.tail (compact ctx) b hb).trans (stateGather_eq r lo.tail ctx).symm
  have hi (r : List FE2) : (input r lo.tail (compact ctx).ctx (compact ctx).digits).get (compact ctx) (padRows ctx).read = inputPages r (compact ctx) := input_eq r lo.tail ctx hl
  cases top <;> simp only [physical,hs,hi,he,lanes_eq,physicalPages,scaleRuns] <;> rfl

private theorem orbitEq (k : Nat) (r : List FE2) (i : Nat) :
    eqAtF (r.map (invFrobFE2 k)) i = invFrobFE2 k (eqAtF r i) := by
  apply FE2.toE2_injective
  simp only [Lvm6.V.toE2_eqAtF,toE2_invFrobFE2,invFrobE2_eqAtF,List.map_map]
  congr 2
  exact funext fun x => toE2_invFrobFE2 k x

private theorem orbitPair (k n : Nat) (r p : List FE2) :
    lowPair id n (r.map (invFrobFE2 k)) p = lowPair (invFrobFE2 k) n r p := by
  induction n generalizing r p with
  | zero => rfl
  | succ n ih =>
    rw [lowPair,lowPair,← List.map_take,← List.map_drop,ih]
    simp only [orbitEq,id_eq]

structure Part where
  cols : ColFn × ColFn
  bottom : List FE2
  top : List FE2
  a : FE2
  c : FE2
  fixed : FE2
  planePoint : List FE2
  weights : Array FE2

def makePart (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) : Part :=
  let f := invFrobFE2 k.val
  ⟨cols k, coeffRow sp.1 k, coeffRow sp.2 k, f μ, f (μ*μ),
    sumRangeFE2 128 (planePage k (o.ry.drop 14)),
    (o.ry.take 14).map f,
    Array.ofFn fun i : Fin 64 => f (eqAtFB ((o.ry.take 14).drop 8) i.val)⟩

def Part.get (t : Part) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) :=
  let plane := m2B (m2B (lowPair id 8 t.planePoint lo) t.fixed)
    (sumRangeFE2 64 (fun i => m2B (t.weights.getD i 0) (g.ctx.page (8128+i))))
  physical t.cols.1 false t.bottom g lo b pads + t.a * physical t.cols.2 true t.top g lo b pads + t.c * plane

theorem part_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult)
    (μ : FE2) (k : Fin 32) (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis)
    (hb : Periodic.Supports b ctx) (hl : ctx.low = eqAtFB lo.tail) :
    (makePart cols sp o μ k).get (compact ctx) lo b (padRows (compact ctx).ctx).read =
      partPages cols sp o μ k (prepPages ctx) lo := by
  rw [show (padRows (compact ctx).ctx).read = (padRows ctx).read by rfl]
  simp only [makePart,Part.get,orbitPair,physical_eq _ _ _ _ ctx lo b hb hl,partPages,planePages]
  rfl

/-- Materialize all three equality factors before visiting typed addresses. -/
def typed (r lo : List FE2) (ctx : DotContext) (u v t : Pages) : FE2 :=
  let n := 2^(r.take 7).length
  let m := 2^((r.drop 7).take 7).length
  let upper := fun i => m2B (v i) (t (i/m))
  let w := fun i => m2B (u i) (upper (i/n))
  let low := lowPair id 7 r lo
  let cell := fun a b => m2B (w a) (m2B (ctx.low b) (ctx.page (b/128)))
  let run := fun a b len =>
    if a%128 = 0 ∧ b%128 = 0 then
      m2B low (sumRangeFE2 (len/128) (fun i => m2B (upper (a/128+i)) (ctx.page (b/128+i)))) +
        sumRangeFE2 (len%128) (fun j => cell (a+(128*(len/128)+j)) (b+(128*(len/128)+j)))
    else sumRangeFE2 len fun i => cell (a+i) (b+i)
  let slot := fun i => eqAtFB r i * (address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  run 0 (24*page) (17*page) +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (Stripes.reads u ctx.low upper ctx.page n lo.length
    (sumRangeFE2 4 (fun i => slot (mdY+i)))))))

def scalar (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * typed o.ry lo.tail ctx (eqTable (o.ry.take 7)).read
      (eqTable ((o.ry.drop 7).take 7)).read (eqTable ((o.ry.drop 7).drop 7)).read

theorem scalar_eq (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2)
    (h : ctx.low = eqAtFB lo.tail) :
    scalar o ctx lo = scalarCache o ctx lo := by
  have hx (l : Nat) : (xsY+512*l+60)%128 ≠ 0 := by unfold xsY pubY sigY trY; omega
  have hy (l : Nat) : (ysY+512*l+60)%128 ≠ 0 := by unfold ysY xsY pubY sigY trY; omega
  simp only [scalar,eqTable_eq,scalarCache,typed,typedCache,pairCache,splitEq,tripleEq,
    h,cacheEq_eq,Stripes.reads_eq,Stripes.full,hx,hy,false_and,↓reduceIte,m2B_mul]

structure Ready where
  factor : FE2
  rows : Array (FE2 × Part)
  size : rows.size = 32

def build (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) : Ready :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, makePart cols sp o μ k)
  ⟨out.2,cache,Array.size_ofFn ..⟩

def Ready.run (t : Ready) (o : Wire.FastResult) (g : Prepared) (lo : List FE2) (b : Periodic.Basis) :=
  let pads := (padRows g.ctx).read
  scalar o g.ctx lo + t.factor * (∑ i : Fin 4, ∑ j : Fin 8,
    let k : Fin 32 := ⟨8*i.val+j.val,by omega⟩
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    term.1 * term.2.get g lo b pads)

theorem run_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) (lo hi : List FE2) (vs : Array FE2) :
    (build sp o μ ds cols).run o (compact (context lo.tail hi vs)) lo
      (Periodic.basis (eqTable hi).read vs) =
      byPages sp o μ ds cols (sparseContext lo.tail hi vs) lo := by
  have hl : (compact (sparseContext lo.tail hi vs)).ctx.low = eqAtFB lo.tail := by
    rw [sparseContext_eq]; rfl
  simp only [build,Ready.run,scalar_eq _ _ _ hl,byPages,Array.getElem_ofFn,context_eq,eqTable_eq,cacheEq_eq,
    part_eq _ _ _ _ _ _ _ _ (Periodic.supports lo.tail hi vs) hl]
  rfl

def launch (o : Wire.FastResult) (t : Ready) : Built Dot7 :=
  ⟨fun lo hi _ vs => t.run o (compact (context lo.tail hi vs)) lo
    (Periodic.basis (eqTable hi).read vs)⟩

end Tables

open Tables in
def dotBuilt (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Built Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    launch o (build sp o μ ds cols)
  else ⟨dotBasis x sp o μ ts ds cols⟩

open Tables in
def dotTables (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) : Dot7 :=
  if sp.1.point.length = 15 ∧ sp.2.point.length = 15 then
    (launch o (build sp o μ ds cols)).read
  else dotBasis x sp o μ ts ds cols

theorem dotTables_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) :
    dotTables x sp o μ ts ds cols = dotFused x sp o μ ts ds cols := by
  simp only [dotTables,Tables.launch,Tables.run_eq,dotFused]

theorem dotBuilt_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns) :
    (dotBuilt x sp o μ ts ds cols).read = dotTables x sp o μ ts ds cols := by
  unfold dotBuilt dotTables
  split <;> rfl

end Packed674.Unified.Terminal.Grid
