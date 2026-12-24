import UnifiedLevels
import UnifiedRecovery
import UnifiedWitness

namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront Lvm6.Inner4Ary.XDesc
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

/-- Each column stores the real coordinate of one 14-bit slice. -/
def Stores (s : St) (q : Stack) : Prop :=
  ∀ m < 256, ∀ r < stride4, rd s.M (source m + r) = (q (m * stride4 + r)).toBitVec

/-- Conditional on the Fiat–Shamir history and the interactive recovery event,
    the actual machine memory contains the unique recovered stack. -/
theorem decode_stack {c : Digest} {π : Proof} {L : Log} {h : List Ev} {ns : NS4}
    {x y : Hdr4}
    (hs : π.size = proofSize)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (nh : ¬ StateHit L)
    (caps : ns.caps = [(952,22,6,1552),(68992,20,6,512)])
    (events : List.Forall₂ (NV4MatchesSrc4 query π L) ns.acc.reverse sources)
    (hist : History π L ns h)
    (good : recovered x y h) (evidence : descentEvidence h)
    (s : St) (inv : Inv s.M) (empty : s.o = #[])
    (hsz : logBase + L.length + L.length ≤ s.M.size) (space : 2^36 ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I descent (semXIR I front s)
    Inv t.M ∧ t.o = #[] ∧ t.M.size = s.M.size ∧ ∃ q, jointOK x y q ∧ Stores t q := by
  intro I t
  obtain ⟨hf, cm⟩ := history_rows caps events hist
  obtain ⟨pin,cl,ma,tie,ev⟩ := evidence
  obtain ⟨rs0,o0,rs1,sc,g0,tf,g1,a1,c1,mi,mo,ms,r0,r1,ch0,hi,ch1,scalar⟩ :=
    load_opening hs hq ht nh hf ev s inv empty hsz
  obtain ⟨U,deg,agreeU,weight,ti,to',ts,stored⟩ :=
    descent_sem (I := I) (rs0 := rs0) (o0 := o0) (rs1 := rs1) (sc := sc)
      cm ma g0 tf g1 a1 c1 _ mi mo (ms.symm ▸ space) r0 r1 ch0 hi ch1 scalar
  have close : dec4 U ∈ ball4 h :=
    ⟨U,(mem_tupleList _ _ _ _ _).mpr ⟨deg,agreeU⟩,rfl⟩
  have cand := tie _ close (hhold4 cl (commits h) U deg agreeU weight)
  obtain ⟨q,hq',ok⟩ := good
  have eq : q = dec4 U := pin.2 hq' cand
  exact ⟨ti,to',ts.trans ms,dec4 U,eq ▸ ok,stored⟩

end Packed674.Unified.Machine
