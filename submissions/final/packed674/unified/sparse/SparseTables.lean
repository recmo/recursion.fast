import SparseStripes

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

def makeState (r lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : State :=
  ⟨Periodic.scaled (prepareGather 20 (eqTable (r.drop 7)).read) b
    (lowPair id 7 r lo) (m2B (repeated r) (ctx.low 127)), b.high⟩

def State.get (s : State) (r lo : List FE2) (g : Prepared) (l : Nat) :=
  if l < 150 then
    Periodic.fastRow s.rows s.high l
  else stateRuns r lo g.ctx l

theorem state_eq (r lo : List FE2) (g : Prepared) (b : Periodic.Basis)
    (hb : Periodic.Supports b g.ctx) :
    (makeState r lo g.ctx b).get r lo g = stateRuns r lo g.ctx := by
  funext l
  by_cases h : l < 150
  · simp only [makeState,State.get,h,↓reduceIte,eqTable_eq,Periodic.scaled_eq b g.ctx hb _ _ _ l h,
      Periodic.row_eq b g.ctx hb _ _ h,
      stateRuns,sumRangeFE2_eq,m2B_mul]
  · simp only [State.get,h,↓reduceIte]

def compact (ctx : DotContext) : Prepared := ⟨ctx,#[],prepareGather 128 ctx.low⟩

structure Input where
  u : Pages
  v : Pages
  w : Pages
  sig : Array FE2
  direct : Array GatherFactor
  spill : Array GatherFactor
  c0 : FE2
  c1 : FE2
  v0 : FE2
  v1 : FE2
  v2 : FE2

def makeInput (u v : Pages) (n : Nat) (ctx : DotContext) : Input :=
  let w := fun i => m2B (u i) (v (i/n))
  let sig := Array.ofFn fun q : Fin 4 =>
    Stripes.slice (fun i => m2B (w (2052+i)) (ctx.low ((60+i)%128))) q
  let base := streamBase/128
  let carries := Array.ofFn fun q : Fin 18 =>
    sumRangeFE2 16 fun t => m2B (v t) (ctx.page (base+q.val+17*t))
  let wt := fun t extra =>
    let i := 113*t%128
    m2B (u i) (carries.getD (17*i/128+extra) 0)
  let direct := prepareGather 128 fun t => wt t 0
  let spill := prepareGather 16 fun t => wt (112+t) 1
  let bucket := fun q => sumRangeFE2 128 fun i =>
    if (127+i)/128 = q then m2B (u i) (ctx.low ((127+i)%128)) else 0
  ⟨u,v,w,sig,direct,spill,bucket 0,bucket 1,m2B (w 2048) (ctx.low 127),
    sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
    sumRangeFE2 31 (fun i => m2B (w (2452+i)) (ctx.low (19+i)))⟩

def input (r : List FE2) (ctx : DotContext) : Input :=
  let u := (eqTable (r.take 7)).read
  let v := (eqTable (r.drop 7)).read
  let n := 2^(r.take 7).length
  makeInput u v n ctx

def Input.get (x : Input) (g : Prepared) (l : Nat) : FE2 :=
  let a := yAddr 0 l - 1
  let carry := fun q => sumRangeFE2 16 fun t => m2B (x.v t) (g.ctx.page (a/128+q+t))
  let cont := m2B x.c0 (carry 0) + m2B x.c1 (carry 1)
  let tails := m2B x.v0 (g.ctx.page (a/128+16)) + m2B x.v1 (g.ctx.page (a/128+17)) +
    m2B x.v2 (g.ctx.page (a/128+20))
  cont - m2B (x.w 0) (m2B (g.ctx.low a) (g.ctx.page (a/128))) + tails +
    if l < 17 then
      let msg := if l < 17 then
        dotGFArr x.direct g.digits 0 l (128-l) + dotGFArr x.spill g.digits (16-l) 0 l
        else messageRuns x.u x.v g.ctx (streamBase+l)
      let sig := ∑ q : Fin 4, m2B (x.sig.getD q.val 0) (g.ctx.page (7936+4*l+q.val))
      msg + sumRangeFE2 4 (fun i => m2B (x.w (2048+i)) (pageRead g.ctx (messageRead (2048+i) l))) +
        sig
    else 0

theorem input_eq (r : List FE2) (g : Prepared) :
    (input r g.ctx).get g = inputPages r g := by
  funext l
  simp only [input,eqTable_eq,makeInput,Input.get,inputPages,splitEq,continueRuns,
    suffixGather,messageGather,sigCache,Stripes.slice_eq,m2B_mul,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    Fin.isLt,dite_true,Option.getD_some,Array.getElem_ofFn]

def lanes (col : ColFn) (lo : List FE2) (state : Pages) (first : Option Pages) : FE2 :=
  let a := eqAtFB (lo.take 1) 0
  let b := eqAtFB (lo.take 1) 1
  let eval := match first with
    | none => state
    | some bottom => fun l => if l < 25 then bottom l else state (l-25)
  sumRangeFE2 150 fun l => m2B (m2B (col 0 l) a + m2B (col 1 l) b) (eval l)

def physical (col : ColFn) (top : Bool) (r : List FE2) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) :=
  let state := (makeState r lo.tail g.ctx b).get r lo.tail g
  lanes col lo state (if top then none else some ((input r g.ctx).get g))

theorem physical_eq (col : ColFn) (top : Bool) (c : KClaimF) (k : Fin 32)
    (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis) (hb : Periodic.Supports b ctx) :
    physical col top (coeffRow c k) (compact ctx) lo b =
      physicalPages col top c k (prepPages ctx) lo := by
  have he (r : List FE2) : inputPages r (compact ctx) = inputPages r (prepPages ctx) := rfl
  have hs (r : List FE2) :
      (makeState r lo.tail (compact ctx).ctx b).get r lo.tail (compact ctx) =
      stateGather r lo.tail (prepPages ctx).ctx (prepPages ctx).rows :=
    (state_eq r lo.tail (compact ctx) b hb).trans (stateGather_eq r lo.tail ctx).symm
  cases top <;> simp only [physical,hs,input_eq,he,lanes,physicalPages,scaleRuns] <;> rfl

structure Part where
  cols : ColFn × ColFn
  bottom : List FE2
  top : List FE2
  a : FE2
  c : FE2
  fixed : FE2
  weights : Array FE2

def makePart (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (k : Fin 32) : Part :=
  let f := invFrobFE2 k.val
  ⟨cols k, coeffRow sp.1 k, coeffRow sp.2 k, f μ, f (μ*μ),
    sumRangeFE2 128 (planePage k (o.ry.drop 14)),
    Array.ofFn fun i : Fin 64 => f (eqAtFB ((o.ry.take 14).drop 8) i.val)⟩

def Part.get (t : Part) (r : List FE2) (k : Fin 32) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) :=
  let plane := m2B (m2B (lowPair (invFrobFE2 k.val) 8 (r.take 14) lo) t.fixed)
    (sumRangeFE2 64 (fun i => m2B (t.weights.getD i 0) (g.ctx.page (8128+i))))
  physical t.cols.1 false t.bottom g lo b + t.a * physical t.cols.2 true t.top g lo b + t.c * plane

theorem part_eq (cols : Columns) (sp : KClaimF × KClaimF) (o : Wire.FastResult)
    (μ : FE2) (k : Fin 32) (ctx : DotContext) (lo : List FE2) (b : Periodic.Basis)
    (hb : Periodic.Supports b ctx) :
    (makePart cols sp o μ k).get o.ry k (compact ctx) lo b =
      partPages cols sp o μ k (prepPages ctx) lo := by
  simp only [makePart,Part.get,physical_eq _ _ _ _ ctx _ b hb,partPages,planePages]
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
  scalar o g.ctx lo + t.factor * (∑ i : Fin 4, ∑ j : Fin 8,
    let k : Fin 32 := ⟨8*i.val+j.val,by omega⟩
    let term := t.rows[k.val]'(by rw [t.size]; exact k.isLt)
    term.1 * term.2.get o.ry k g lo b)

theorem run_eq (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) (lo hi : List FE2) (vs : Array FE2) :
    (build sp o μ ds cols).run o (compact (context lo.tail hi vs)) lo
      (Periodic.basis (eqTable hi).read vs) =
      byPages sp o μ ds cols (sparseContext lo.tail hi vs) lo := by
  have hl : (compact (sparseContext lo.tail hi vs)).ctx.low = eqAtFB lo.tail := by
    rw [sparseContext_eq]; rfl
  simp only [build,Ready.run,scalar_eq _ _ _ hl,byPages,Array.getElem_ofFn,context_eq,eqTable_eq,cacheEq_eq,
    part_eq _ _ _ _ _ _ _ _ (Periodic.supports lo.tail hi vs)]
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
