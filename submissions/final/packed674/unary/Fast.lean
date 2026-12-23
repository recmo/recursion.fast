import PackedInner
import PackedBundle0363

namespace Packed674.Unary.Fast
open LeanVM.Parameters Lvm Lvm.Typed Lvm6 Lvm6.V
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Asm
open Lvm.E2V (bitsF)
open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem point (y : List FE2) (n i : ℕ) :
    eqPtF (bitsF i n) y = E2V.eqAtF (y.take n) i := by
  apply FE2.toE2_injective
  rw [toE2_eqPtF, toE2_eqAtF, List.map_take, ← C44.eqPt_bitsF']
  exact congrArg (fun x => eqPt x (y.map FE2.toE2)) (map_bitsF tE i n)

/-- Compute a register region once at startup. When its source and target
    are aligned, the whole equality sum factors into two high parts and a
    single low-part dot product. -/
def addr (ti : Ty.TInst6) (s : YSrc) : ℕ → ℕ :=
  match s with
  | .com => ti.comW
  | .ks => ti.ksW
  | .sigma => ti.sigmaW
  | .sflat => ti.sflatW
  | _ => fun _ => 0

def live (ti : Ty.TInst6) (s : YSrc) (y : ℕ) : Bool :=
  match s with
  | .sflat => decide (y - regBase6 ti.lay .sflat < 2 ^ 15)
  | .com | .ks | .sigma => true
  | _ => false

def regular (ti : Ty.TInst6) (s : YSrc) : Bool :=
  ti.lay.yregs.all fun r => r.src != s ||
    (List.range (2 ^ r.log)).all fun i =>
      live ti s (r.base+i) == live ti s r.base &&
      addr ti s (r.base+i) == addr ti s r.base + i

def plan (ti : Ty.TInst6) (s : YSrc) : List FE2 → List FE2 → FE2 :=
  if regular ti s then
    fun ry X => (ti.lay.yregs.map fun r =>
      if r.src == s && live ti s r.base then regTermF ry (X.take 21) (addr ti s) r
      else 0).sum
  else regWeight4F ti s

theorem plan_eq (ti : Ty.TInst6) (s : YSrc) (ry X : List FE2) :
    plan ti s ry X = regWeight4F ti s ry X := by
  unfold plan
  split
  case isFalse => rfl
  next ok =>
    have h : regWeight4F ti s ry X = Ty.regSumW ti (· == s) (fun y =>
        if live ti s y then E2V.eqAtF ry y * E2V.eqAtF (X.take 21) (addr ti s y) else 0) := by
      cases s <;> simp [regWeight4F, live, addr, point, Ty.regSumW]
    rw [h]
    simp only [regular, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at ok
    unfold Ty.regSumW
    refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
    by_cases hs : r.src = s
    · have hreg := (ok r hr).resolve_left (not_not.mpr hs)
      have hl := fun i hi => (hreg i hi).1
      have hw := fun i hi => (hreg i hi).2
      simp only [hs, beq_self_eq_true, Bool.true_and, ↓reduceIte]
      rw [regTermF_eq _ _ _ _ hw]
      cases he : live ti s r.base
      · simp only [Bool.false_eq_true, ↓reduceIte]
        symm
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        simp [hl i (List.mem_range.mp hi), he]
      · simp only [↓reduceIte]
        exact congrArg List.sum (List.map_congr_left fun i hi => by
          simp [hl i (List.mem_range.mp hi), he])
    · simp [hs]

def carry (lam rho pt : List FE2) : FE2 :=
  let lo := (pt.take 21).take 15
  let hi := (pt.take 21).drop 15
  let tab := (cmTabF (rho.take 11) lam lo 1590 17).getD 0 0
  ∑ j ∈ range 2, E2V.eqAtF [rho.getD 11 0] j * (E2V.eqAtF hi (10+j) * tab)

theorem carry_eq (lam rho pt : List FE2) :
    carry lam rho pt =
    ∑ p ∈ (range 17 ×ˢ range 2) ×ˢ range 1590,
      (E2V.eqAtF lam p.1.1 * E2V.eqAtF [rho.getD 11 0] p.1.2 * E2V.eqAtF (rho.take 11) p.2) *
        eqPtF (bitsF (17 * p.2 + p.1.1 + 2 ^ 15 * (10 + p.1.2)) 21) pt := by
  simp only [carry, sum_product]
  rw [sum_comm (s := range 17) (t := range 2)]
  refine sum_congr rfl fun j _ => ?_
  have h := C44.cMW_eqW 21 15 (10+j) 1590 (by decide)
    (lam.map FE2.toE2) ((rho.take 11).map FE2.toE2) (pt.map FE2.toE2)
  rw [sum_product] at h
  apply FE2.toE2_injective
  simp only [toE2_mul', cmTabF_spec _ _ _ _ _ _ (by decide : 0 < 72), toE2_eqAtF,
    List.map_drop, List.map_take] at *
  rw [← h]
  rw [Finset.mul_sum, ← coe_tE, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, map_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [List.map_take, coe_tE, toE2_mul', toE2_eqAtF, toE2_eqPtF,
    show ∀ v n, (bitsF v n).map FE2.toE2 = bitsF v n from fun v n => map_bitsF tE v n]
  ring


open RecursionFast Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Ty2
open Lvm.E2V (eqAtF)

-- These partial applications are closed values. Build all eight plans once.
structure Table where
  com : List FE2 → List FE2 → FE2
  ks : List FE2 → List FE2 → FE2
  sig : List FE2 → List FE2 → FE2
  flat : List FE2 → List FE2 → FE2

def make (ti : Ty.TInst6) : Table :=
  ⟨plan ti .com, plan ti .ks, plan ti .sigma, plan ti .sflat⟩

def left := make tiPure4
def right := make tiLeaf4Copy1

def applyTable (t : Table) (s : YSrc) : List FE2 → List FE2 → FE2 :=
  match s with
  | .com => t.com
  | .ks => t.ks
  | .sigma => t.sig
  | .sflat => t.flat
  | _ => fun _ _ => 0

theorem table_eq (ti : Ty.TInst6) (s : YSrc) (r x : List FE2) :
    applyTable (make ti) s r x = regWeight4F ti s r x := by
  cases s <;> first | exact plan_eq _ _ _ _ | rfl

def region (s : YSrc) (ry22 : List FE2) (v : FE2) : FClaim :=
  let ry := ry22.take 21
  let ty := ry22.getD 21 0
  ⟨fun X => (1 + ty) * applyTable left s ry X + ty * applyTable right s ry X, v⟩

theorem region_eq (s : YSrc) (r : List FE2) (v : FE2) :
    region s r v = reg2Claim4F true s r v := by
  simp only [region, reg2Claim4F, left, right, table_eq, ↓reduceIte]

def spongeClaims (sp : List FE2 × List FE2 × (HeadOutF × EndOutF)) (lk : Link2OutF) : List FClaim :=
  let rS := sp.1
  let lam := lk.kchal.drop 12
  let rho' := lk.shift
  [pcF (rS ++ sp.2.2.1.ϱm ++ [0, 0], sp.2.2.1.cout)] ++
  ((List.range 25).map fun l => pcF (rS ++ bitsF (96 + l) 9, sp.2.1.getD l 0)) ++
  [⟨fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPtF (rho' ++ bitsF (96 + l) 9) pt, lk.vals.getD 0 0⟩,
   ⟨fun pt => ∑ l ∈ range 25, eqAtF lam l * eqPtF (rho' ++ bitsF l 9) pt, lk.vals.getD 1 0⟩,
   ⟨fun pt => carry lam rho' pt, lk.vals.getD 2 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 9 ++ [rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 3 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 6 ++ [0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 4 0⟩,
   ⟨fun pt => ∑ l ∈ range 17, eqAtF lam l * eqPtF ((rho'.take 2 ++ [1, 1, 1, 1, 0, 0, 0, rho'.getD 11 0]) ++ bitsF (1536 + l) 11) pt, lk.vals.getD 5 0⟩]


theorem sponge_eq : spongeClaims = spClaims4F := by
  funext sp lk
  simp only [spongeClaims, spClaims4F, carry_eq]

def sponge (isB2 : Bool) : VF (SliceF × List FClaim) :=
  Lvm6.V.VF.bind (fSpCaller6D8 12) fun sp =>
  Lvm6.V.VF.bind (fKsLinkProg2 isB2) fun lk =>
  Lvm6.V.VF.pure (⟨sp.2.2.2.pt ++ [0, 0], sp.2.2.2.s⟩, spongeClaims sp lk)

def regions (ry rv : List FE2) : List FClaim :=
  [region .sflat ry (rv.getD 1 0),
   region .sigma ry (rv.getD 2 0),
   region .com   ry (rv.getD 0 0),
   region .ks    ry (rv.getD 3 0)]

def typed (x : Hdr4) : VF (List FClaim) :=
  Lvm6.V.VF.guard (decide (x.accIn.1.length = phiVarsBoth)) <|
  Lvm6.V.VF.bind fZeroQ2_3 fun z =>
  Lvm6.V.VF.bind (fWire2Inner4 true x z.1 z.2) fun w =>
  Lvm6.V.VF.bind (fQaccBoth (FE2.ofE2 x.accIn.2) (x.accIn.1.map FE2.ofE2)
      (z.1.take Lvm.Typed.xVars ++ w.2.1.1.take Lvm.Typed.yVars) w.2.2.1 w.2.2.2.1) fun _ =>
  Lvm6.V.VF.pure (regions w.2.1.1 w.2.2.2.2)

def pureVF (x : Hdr4) : VF Bool :=
  Lvm6.V.VF.bind (fCommit4 98) fun c0 =>
  Lvm6.V.VF.bind (sponge true) fun s =>
  Lvm6.V.VF.bind (typed x) fun ty =>
  Lvm6.V.VF.bind (fRing4 17 s.1 (c0 ++ s.2 ++ ty)) fun cl =>
  fOpen4 true cl


theorem regions_eq : regions = ty2Claims4F true := by
  funext ry rv
  simp only [regions, ty2Claims4F, region_eq]

theorem pure_eq : pureVF = fPure4VF true := by
  funext x
  simp only [pureVF, fPure4VF, sponge, fSponge4Pure, typed, fTyped4Pure, sponge_eq, regions_eq]

def decideInner (π : ByteArray) (acc : List NV4) : Bool :=
  ksRegAffInner4B && FInner4 fLeaf4Concrete
    (fun b x => if b then ofVF (pureVF x) else fPure4Concrete false x) π acc

theorem decideInner_eq : decideInner = FInner4Concrete := by
  have eq : (fun b x => if b = true then ofVF (pureVF x) else fPure4Concrete false x) =
      fPure4Concrete := by
    funext b x
    cases b <;> simp [pure_eq, fPure4Concrete]
  unfold decideInner FInner4Concrete
  rw [eq]

def fast : Lvm.T.SProg := fun vk c π =>
  if Cert.isB π then Packed674.succinct vk c π
  else VInner4Fast (guardGate4 decideInner) vk c π

theorem fast_eq : fast = Packed674.succinct := by
  funext vk c π
  unfold fast
  split
  · rfl
  next h =>
    simp [Packed674.succinct, CombinedWire.VScFinal, h, decideInner_eq]

def candidate : Submission :=
  { Machine.candidate Machine.packedProgram with V := VTw.VwithS fast }

theorem certified : CertificateR XB.declared6B candidate := by
  unfold candidate
  rw [fast_eq]
  exact Machine.packedCertificate

end Packed674.Unary.Fast
