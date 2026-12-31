import Child76Tail
import Child76Glue
import TerminalWiring

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)

open Lvm6.Leaf.Dep
def openingProgram (pa pb : Array Nat) (gate : Cell) (σc : C2)
    (w0 : List RndC → List C2 → Cell → BM C2)
    (a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam a1Rnd a1Sc a1Pos a1Sum : ℕ)
    (o0 o1 : Open4Q) (e0 e1 : ℕ) : BM Unit := do
  let (r0,c0,p0) ← levelGenW4_2 (kq := 6) 7 14 o0.t (fun _ _ => pure [])
    (Trial.publicVals pa) a0Rnd a0Hi a0Ood a0Y a0Pos a0Lam o0 e0 97 gate
  let s1 ← claimGlue2G σc r0 c0
  let w1 := Trial.glue pa w0 r0 c0 p0
  let _ ← finGen4 (kq := 3) 518 9 6 (fun _ _ => pure [])
    (fun rc _ rows g => finalFold pb rc rows g)
    (fun _ _ _ => pure ((List.range pb.size).map fun i => ld2 (pbC+400+2*i))) w1
    a1Rnd a1Sc a1Pos a1Sum o1 e1 128 s1 gate
  pure ()

def suffixProgram (pa pb : Array Nat) (σc : C2) (w0 : List RndC → List C2 → Cell → BM C2) :=
  openingProgram pa pb gateC σc w0 (address 0) (address 21) (address 24) (address 25)
    (address 26) (address 27) (address 29) (address 47) (address 49) (address 51)
    row0 row1 (eLane6 plan row0.i0) (eLane6 plan row1.i0)

variable {M : Mem} {t : TreeOutC} {o : PureOutE} {r : Results} {rp : RingPhC}
  {ctx : Ctx} {z one : C2} {cl : StackClaim6}
theorem weight_ok (y : Hdr4) (rep : Matches M t o r)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (mode : ev2 M o.isB2 = 1) (hz : ev2 M z = 0) (hone : ev2 M one = 1)
    (ring : RingPhRep (slices (r.high y) r.low) (r.stackClaims M y) M rp cl) :
    WAt (ℓ := 7) (fun M' => M' = M) (weight cl) (initialWeight t o z one rp) := by
  intro c M' h rc rs hr hl τ hτ gate hg
  subst M'
  have n : τ.length = 15 := hτ
  have hxlen : (τ ++ rc.map (·.α)).length = 22 := by
    rw [List.length_append,List.length_map,List.Forall₂.length_eq hr,hl,n]
  refine hsA_mono (point_weight y rep gs ks mode hz hone ring hxlen hg) fun w hw => ?_
  have hα : (rs.map (·.α)).length = 7 := by rw [List.length_map,hl]
  have hma : Lvm6.Whir.MA ((rs.map (·.α)).length + 15) (weight cl).2 := by
    rw [hα]; exact MA_weight _ (batch_ma rep y ring)
  rw [wFolds_snd 7 rs _ hl,foldsT_MA _ _ 15 hma]
  have hpad : Lvm6.Whir.padN 22 (rs.map (·.α) ++ τ.map (ev2 M)) = rs.map (·.α) ++ τ.map (ev2 M) := by
    have e : (rs.map (·.α) ++ τ.map (ev2 M)).length = 22 := by
      rw [List.length_append,hα,List.length_map,n]
    exact List.ext_getElem (by simp [Lvm6.Whir.padN,e]) fun i _ h2 => by
      simp only [Lvm6.Whir.padN,List.getElem_ofFn]; rw [List.getD_eq_getElem _ _ h2]
  unfold weight
  dsimp only
  rw [hpad,List.drop_left' hα,List.take_left' hα,hw,List.map_append,rndsRep_alpha hr]


end Trial.Entry.Child76.Refine
