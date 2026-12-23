import UnifiedDotCache

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def tripleEq (r : List FE2) : Nat → FE2 :=
  let u := cacheEq (r.take 7)
  let v := splitEq (r.drop 7)
  let n := 2^(r.take 7).length
  fun i => u i * v (i/n)

theorem tripleEq_eq (r : List FE2) : tripleEq r = eqAtFB r := by
  funext i
  simp only [tripleEq,splitEq_eq,cacheEq_eq,eqAtFB_eq,← eqAtF_append,List.take_append_drop]

def pairCache (r lo : List FE2) (ctx : DotContext) : Nat → Nat → Nat → FE2 :=
  let w := tripleEq r
  let upper := splitEq (r.drop 7)
  let low := lowPair id 7 r lo
  let cell := fun a b => w a * (ctx.low b * ctx.page (b/128))
  fun a b n =>
    if a%128 = 0 ∧ b%128 = 0 then
      low * sumRangeFE2 (n/128) (fun i => upper (a/128+i) * ctx.page (b/128+i)) +
        sumRangeFE2 (n%128) (fun j => cell (a+(128*(n/128)+j)) (b+(128*(n/128)+j)))
    else sumRangeFE2 n fun i => cell (a+i) (b+i)

private theorem full_block (r lo hi : List FE2) (vs : Array FE2) (a b : Nat)
    (hlo : lo.length = 7) :
    lowPair id 7 r lo * (eqAtFB (r.drop 7) a * pageDot hi vs b) =
      ∑ i ∈ range 128, eqAtFB r (i+128*a) * gather lo hi vs (i+128*b) := by
  have h := lowPair_eq id (fun _ _ => rfl) 7 a 0 r lo
  simp only [id_eq,Nat.mul_zero,add_zero,List.drop_eq_nil_of_le (le_of_eq hlo),
    eqAtF_nil,mul_one,show (2:Nat)^7 = 128 by decide] at h
  rw [← mul_assoc,eqAtFB_eq,← h,sum_mul]
  refine sum_congr rfl fun i hi' => ?_
  rw [gather_eq _ _ _ _ hlo]
  simp only [eqAtFB_eq,dot_page _ _ _ hlo i b (mem_range.mp hi'),mul_assoc]

theorem pairCache_eq (r lo hi : List FE2) (vs : Array FE2) (a b n : Nat)
    (hlo : lo.length = 7) :
    pairCache r lo (dotContext lo hi vs) a b n =
      dot7 (fun p => pairedRun 32 r p a b n) lo hi vs.toList := by
  simp only [pairedRun_eq]
  change _ = dot7 (fun p => sumRangeFE2 n (fun i => eqAtFB r (a+i) * eqAtFB p (b+i))) lo hi vs.toList
  simp only [sumRangeFE2_eq,dot_sum,dot7_scale,← gather_eq _ _ _ _ hlo]
  simp only [pairCache,tripleEq_eq,splitEq_eq,dotContext_eq,sumRangeFE2_eq]
  split
  next h =>
    conv_rhs => rw [show n = 128*(n/128)+n%128 by omega,sum_range_add,sum_range_mulW]
    rw [mul_sum]
    refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
    rw [full_block _ _ _ _ _ _ hlo]
    refine sum_congr rfl fun i _ => ?_
    rw [show i+128*(a/128+j)=a+(i+128*j) by omega,
      show i+128*(b/128+j)=b+(i+128*j) by omega]
  · rfl

def typedCache (r lo : List FE2) (ctx : DotContext) : FE2 :=
  let run := pairCache r lo ctx
  let slot := fun i => eqAtFB r i * (address i).elim 0 (fun j => ctx.low j * ctx.page (j/128))
  run 0 (24*page) (17*page) +
  (run (48*page) (41*page) (5*page) +
  (run trY streamBase 34875 +
  (run sigY sigBase 597 +
  (sumRangeFE2 17 (fun l => run (xsY+512*l+60) (xAddr 0 l) 449) +
  (sumRangeFE2 4 (fun l => run (ysY+512*l+60) (yAddr 2052 l) 449) +
    sumRangeFE2 4 (fun i => slot (mdY+i)))))))

theorem typedCache_eq (r lo hi : List FE2) (vs : Array FE2) (hlo : lo.length = 7) :
    typedCache r lo (dotContext lo hi vs) = dot7 (typedOpt r) lo hi vs.toList := by
  have slot (i : Nat) :
      eqAtFB r i * (address i).elim 0 (fun j => (dotContext lo hi vs).low j *
        (dotContext lo hi vs).page (j/128)) =
      dot7 (fun p => eqAtFB r i * (address i).elim 0 (fun j => eqAtFB p j)) lo hi vs.toList := by
    cases address i with
    | none => simp [dot7,sumR_eq_sum']
    | some j =>
      simp only [dotContext_eq,Option.elim,dot7_scale]
      exact congrArg (_ * ·) (gather_eq lo hi vs j hlo)
  change _ = dot7 (fun p =>
    pairedRun 32 r p 0 (24*page) (17*page) +
    (pairedRun 32 r p (48*page) (41*page) (5*page) +
    (pairedRun 32 r p trY streamBase 34875 +
    (pairedRun 32 r p sigY sigBase 597 +
    (sumRangeFE2 17 (fun l => pairedRun 32 r p (xsY+512*l+60) (xAddr 0 l) 449) +
    (sumRangeFE2 4 (fun l => pairedRun 32 r p (ysY+512*l+60) (yAddr 2052 l) 449) +
      sumRangeFE2 4 (fun i => eqAtFB r (mdY+i) *
        (address (mdY+i)).elim 0 (fun j => eqAtFB p j)))))))) lo hi vs.toList
  simp only [typedCache,sumRangeFE2_eq,dot7_add,dot_sum,pairCache_eq _ _ _ _ _ _ _ hlo,slot]

def scalarCache (o : Wire.FastResult) (ctx : DotContext) (lo : List FE2) :=
  if o.coeff = 0 then 0 else
    (1+betaFE2+lo.headD 0) * typedCache o.ry lo.tail ctx

theorem scalarCache_eq (x : Hdr) (o : Wire.FastResult) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) :
    scalarCache o (dotContext lo.tail hi vs) lo = projectDot (scalarOpt x o).f lo hi vs := by
  rw [projectDot_eq]
  by_cases hc : o.coeff = 0
  · simp [scalarCache,scalarOpt,hc,dot7,sumR_eq_sum']
  · have hl : lo.tail.length = 7 := by simp [hlo]
    simp only [scalarCache,scalarOpt,hc,↓reduceIte,liftTowerF,typedCache_eq _ _ _ _ hl,
      dot7,sumR_eq_sum',mul_sum]
    cases lo with
    | nil => simp at hlo
    | cons a t =>
      refine sum_congr rfl fun j _ => ?_
      exact (mul_assoc _ _ _).symm

def dotShared (_x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (_ts : List FE2) (ds : List Digest) : Dot7 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partCache sp o μ k)
  fun lo hi _ vs =>
    let ctx := dotContext lo.tail hi vs
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 ctx lo hi vs)

theorem dotShared_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (lo hi : List FE2) (vs : Array FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dotShared x sp o μ ts ds lo hi vs.toList vs =
      dot7 (claimOfBHF (bundleOpt sp o μ ts) [scalarOpt x o] (ringOutB1F ds)).f lo hi vs.toList := by
  rw [← dotCached_eq x sp o μ ts ds lo hi vs hlo hhi]
  simp only [dotShared,dotCached,scalarCache_eq x o lo hi vs hlo]

end Packed674.Unified.Terminal.Grid
