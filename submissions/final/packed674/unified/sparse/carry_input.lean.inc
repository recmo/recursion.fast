namespace Carry

@[inline] private def bits : List FE2 → FE2 × FE2
  | [] => (1,1)
  | a::_ => (1+a,a)

private theorem bits_eq (r : List FE2) :
    bits r = (eqAtF (r.take 1) 0,eqAtF (r.take 1) 1) := by
  cases r <;> simp [bits,eqAtF_succ]

/- Track both aligned and successor products. A carry either stops at the
   current digit or increments the remaining digits. -/
def pair : Nat → List FE2 → List FE2 → FE2 × FE2
  | 0, r, p => (m2B (eqAtFB r 0) (eqAtFB p 0), 0)
  | n+1, r, p =>
    let t := pair n (r.drop 1) (p.drop 1)
    let (u,v) := bits r
    let (x,y) := bits p
    (m2B (m2B u x + m2B v y) t.1, m2B (m2B v x) t.1 + m2B (m2B u y) t.2)

private theorem odds (f : Nat → FE2) (n : Nat) :
    (∑ i ∈ range (2^(n+1)-1), f i) =
      (∑ j ∈ range (2^n), f (2*j)) + ∑ j ∈ range (2^n-1), f (2*j+1) := by
  have hp : 0 < 2^n := by positivity
  rw [show 2^(n+1)-1 = 2*(2^n-1)+1 by rw [pow_succ]; omega,
    sum_range_succ,sum_range_two_mulW,sum_add_distrib,add_right_comm]
  exact congrArg (· + _) ((sum_range_succ (fun j => f (2*j)) (2^n-1)).symm.trans (by
    rw [Nat.sub_add_cancel hp]))

theorem pair_eq (n : Nat) (r p : List FE2) :
    pair n r p = ((∑ i ∈ range (2^n), eqAtF r i * eqAtF p i),
      ∑ i ∈ range (2^n-1), eqAtF r (i+1) * eqAtF p i) := by
  induction n generalizing r p with
  | zero => simp [pair,m2B_mul,eqAtFB_eq]
  | succ n ih =>
    rw [pair,ih,sum_cube_succW,odds]
    simp only [bits_eq,m2B_mul,mul_sum]
    rw [Prod.mk.injEq]
    constructor
    · refine sum_congr rfl fun i _ => ?_
      rw [eqEven,eqEven,eqOdd,eqOdd]
      ring
    · refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (sum_congr rfl fun i _ => ?_)
      · rw [eqOdd,eqEven]; ac_rfl
      · rw [show 2*i+1+1=2*(i+1) by omega,eqEven,eqOdd]; ac_rfl

theorem next_eq (r p : List FE2) :
    (pair 7 r p).2 =
      dotGFArr (prepareGather 128 (eqAtFB r)) (prepareGather 128 (eqAtFB p)) 1 0 127 := by
  rw [pair_eq,gather_sum _ _ _ _ _ _ _ (by decide) (by decide)]
  simp only [eqAtFB_eq,Nat.zero_add,Nat.add_comm 1]
  rfl

/- The signature slice uses two 8-aligned windows. The shorter slices
   discard just four leading or three trailing terms of the first window. -/
@[inline] def aligned (r p : List FE2) (a b n : Nat) :=
  let v := (eqTable (r.drop 3)).read
  let w := (eqTable (p.drop 3)).read
  m2B (lowPair id 3 r p) (sumRangeFE2 n fun i => m2B (v (a+i)) (w (b+i)))

theorem aligned_eq (r p : List FE2) (a b n : Nat) :
    aligned r p a b n =
      ∑ i ∈ range (8*n), eqAtFB r (8*a+i) * eqAtFB p (8*b+i) := by
  simp only [aligned,eqTable_eq,cacheEq_eq,m2B_mul,sumRangeFE2_eq,eqAtFB_eq]
  rw [mul_sum,sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have h := lowPair_eq id (fun _ _ => rfl) 3 (a+j) (b+j) r p
  simp only [id_eq] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [show i+2^3*(a+j)=8*a+(i+8*j) by omega,show i+2^3*(b+j)=8*b+(i+8*j) by omega]

def sig (r p : List FE2) (u v low : Pages) :=
  let z := aligned r p 0 7 9
  let y := aligned r p 9 0 7
  let x := z - sumRangeFE2 4 (fun i => m2B (u i) (low (56+i)))
  let t := z - sumRangeFE2 3 (fun i => m2B (u (69+i)) (low (125+i)))
  Array.ofFn fun q : Fin 4 =>
    if q.val = 0 then m2B (v 16) x else
      m2B (v (15+q.val)) y + m2B (v (16+q.val)) (if q.val = 3 then t else z)

theorem sig_eq (r p : List FE2) (v : Pages) :
    sig r p (eqAtFB r) v (eqAtFB p) =
      Strides.sigBand (eqAtFB r) v (eqAtFB p) (prepareGather 128 (eqAtFB r))
        (prepareGather 128 (eqAtFB p)) 128 := by
  let f := fun i => eqAtFB r i * eqAtFB p (56+i)
  have hz : aligned r p 0 7 9 = ∑ i ∈ range 72, f i := by
    rw [aligned_eq]
    simp [f]
  have hx : aligned r p 0 7 9 - sumRangeFE2 4 (fun i => m2B (eqAtFB r i) (eqAtFB p (56+i))) =
      ∑ i ∈ range 68, eqAtFB r (4+i) * eqAtFB p (60+i) := by
    rw [hz,show 72 = 4+68 by decide,sum_range_add,sumRangeFE2_eq]
    simp only [f,m2B_mul,← Nat.add_assoc,add_sub_cancel_left]
  have ht : aligned r p 0 7 9 - sumRangeFE2 3 (fun i => m2B (eqAtFB r (69+i)) (eqAtFB p (125+i))) =
      ∑ i ∈ range 69, eqAtFB r (0+i) * eqAtFB p (56+i) := by
    rw [hz,show 72 = 69+3 by decide,sum_range_add,sumRangeFE2_eq]
    simp only [f,m2B_mul,← Nat.add_assoc,Nat.zero_add,add_sub_cancel_right]
  unfold sig Strides.sigBand
  dsimp only [↓reduceIte]
  rw [gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),
    gather_sum _ _ _ _ _ _ _ (by decide) (by decide),hx,ht,hz,aligned_eq]
  simp only [f,Nat.zero_add,show 8*7 = 56 by decide,show 8*9 = 72 by decide,Nat.mul_zero,ite_true]

def suffix (u v low : Pages) :=
  m2B (v 19) (sumRangeFE2 31 fun i => m2B (u (2452+i)) (low (19+i)))

private theorem suffix_eq (u v low : Pages) :
    suffix u v low =
      sumRangeFE2 31 (fun i => m2B (m2B (u (2452+i)) (v ((2452+i)/128))) (low (19+i))) := by
  simp only [suffix,m2B_mul,sumRangeFE2_eq,mul_sum]
  refine sum_congr rfl fun i h => ?_
  have := mem_range.mp h
  rw [show (2452+i)/128 = 19 by omega]
  ac_rfl

/- The shifted low digit is the summation index. At most one of three
   carries applies to each position, and all 17 lanes share its products. -/
def windows (n stride : Nat) (u v : Pages) (p : Array FE2) : Array FE2 :=
  let w := prepareGather (16+n) fun i =>
    m2B (u (i%n)) (p.getD (stride*(i%n)+(16/n-i/n)) 0)
  let d := prepareGather n v
  Array.ofFn fun l : Fin 17 => dotGFArr w d (16-l.val) 0 n

private theorem windows_eq (n s : Nat) (hn : n = 8 ∨ n = 16) (u v : Pages) (p : Array FE2)
    (l : Nat) (hl : l < 17) :
    (windows n s u v p).getD l 0 =
      sumRangeFE2 n fun i => m2B (m2B (u i) (v ((i+l)%n))) (p.getD (s*i+(i+l)/n) 0) := by
  rw [windows]
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hl,Option.getD_some,
    gather_sum _ _ _ _ _ _ _ (by omega) (by omega),sumRangeFE2_eq]
  symm
  refine sum_bij (fun i _ => (i+l)%n) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi j hj h
    have := mem_range.mp hi
    have := mem_range.mp hj
    rcases hn with rfl | rfl <;> omega
  · intro j hj
    have := mem_range.mp hj
    refine ⟨(16-l+j)%n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    rcases hn with rfl | rfl <;> omega
  · intro i hi
    have := mem_range.mp hi
    have h₀ : (16-l+(i+l)%n)%n = i := by rcases hn with rfl | rfl <;> omega
    have h₁ : 16/n-(16-l+(i+l)%n)/n = (i+l)/n := by rcases hn with rfl | rfl <;> omega
    simp only [h₀,h₁,Nat.zero_add,m2B_mul]
    ac_rfl

def inner (u v : Pages) (p : Array FE2) :=
  let w := windows 8 2 u v p
  Array.ofFn fun i : Fin 17 => w.getD i.val 0

private theorem inner_eq (u v : Pages) (p : Array FE2) :
    inner u v p = Strides.core u v p := by
  unfold inner Strides.core
  dsimp only
  refine congrArg Array.ofFn (funext fun q => ?_)
  rw [windows_eq 8 2 (Or.inl rfl) _ _ _ _ q.isLt]
  refine congrArg (sumRangeFE2 8) (funext fun j => ?_)
  rw [show 2*j+(j+q.val)/8=(q.val+17*j)/8 by omega, Nat.add_comm j q.val]

def fastMessage (r lo : List FE2) (v : Pages) (ctx : DotContext) : Built Pages :=
  let full := fun l => messageRuns (eqAtFB r) v ctx (streamBase+l)
  if 4 ≤ r.length ∧ 4 ≤ lo.length then
    let p := Array.ofFn fun q : Fin 18 =>
      sumU (fun t => m2U (v t) (ctx.page (streamBase/128+q.val+17*t))) 0 16
    let t := inner (eqTable (r.drop 4)).read (eqTable (lo.drop 4)).read p
    let h := windows 16 1 (eqTable (r.take 4)).read (eqTable (lo.take 4)).read t
    ⟨fun l => if l < 17 then h.getD l 0 else full l⟩
  else ⟨full⟩

private theorem fastMessage_eq (r lo : List FE2) (v : Pages) (ctx : DotContext) :
    (fastMessage r lo v ctx).read = (message r lo v ctx).read := by
  have help (f : Nat → FE2) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp
  funext l
  unfold fastMessage message
  by_cases h : 4 ≤ r.length ∧ 4 ≤ lo.length
  · simp only [ite_eq_left h]
    by_cases hl : l < 17
    · simp only [ite_eq_left hl,inner_eq,windows_eq 16 1 (Or.inr rfl) _ _ _ _ hl,
        Strides.useCore,Nat.one_mul,sumU_eq,Nat.sub_zero,← List.range_eq_range',help,
        fin_m2U_eq,sumRangeFE2_eq,m2B_mul]
    · simp only [ite_eq_right hl]
  · simp only [ite_eq_right h]

def buildRows (r lo : List FE2) (ctx : DotContext) (u v : Pages) : Input :=
  let w := fun i => m2B (u i) (v (i/128))
  let msg := (fastMessage (r.take 7) lo v ctx).read
  let s := sig (r.take 7) lo u v ctx.low
  let c := m2B (u 0) (ctx.low 127)
  let d := (pair 7 (r.take 7) lo).2
  ⟨w 0,v,(padWords w).read,s,msg,Strides.weights v c d,c,d,m2B (w 2048) (ctx.low 127),
    sumRangeFE2 3 (fun i => m2B (w (2049+i)) (ctx.low i)),
    suffix u v ctx.low⟩

def build (r lo : List FE2) (ctx : DotContext) (digits : Array GatherFactor) : Input :=
  if (r.take 7).length = 7 then
    buildRows r lo ctx (eqTable (r.take 7)).read (eqTable (r.drop 7)).read
  else input r lo ctx digits

theorem build_eq (r lo : List FE2) (ctx : DotContext) (h : ctx.low = eqAtFB lo) :
    build r lo ctx (compact ctx).digits = input r lo ctx (compact ctx).digits := by
  unfold build
  split
  next hr =>
    simp only [input,makeInput,hr,show (2 : Nat)^7 = 128 by rfl,compact,h,eqTable_eq,cacheEq_eq,
      buildRows,sig_eq,next_eq,suffix_eq,fastMessage_eq]
  · rfl

end Carry
