import PublicTerminal76
import PublicEmit76
import PublicInstall76

namespace Packed674.Columns14.PublicTagged
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Trial.Entry Trial.Entry.Child76 Trial.Entry.Capture.Sponge
open Move Encode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 30000

def finish : XIR := .seq (normalization 0) (.seq Move.install Encode.emit)

attribute [local irreducible] normalization Move.install Encode.emit

theorem finish_static : FinishBounds finish := by
  intro t
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := Move.install_static t
  obtain ⟨ew,en,ec,eo⟩ := bounded t
  have fixed : NoLoopT finish := ⟨nl,b,en⟩
  refine ⟨⟨⟨wf,a,ew⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · simp only [finish,outs,no_outputs _ _ no,no_outputs _ _ c,zero_add]
    exact eo
  · have := measured.1
    simp only [finish,sizeIR,sz]
    omega
  · have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finish,Lvm.X.cost,Lvm.X.cost,ct]
    exact (Nat.add_le_add (Nat.add_le_add bd (Nat.add_le_add (Nat.add_le_add e ec) (le_refl _))) (le_refl _)).trans (by decide)

theorem packet_of_install (m : Mem) (q : Stack)
    (read : ∀ j < 35240, rd m (tB6+j) = Unified.Emit.lane q j) :
    child m tB6 (tB6+34643) = stackPacket q := by
  have tr := readTrace6_congr (blkLens spec76.trBlks) (W := fun j => rd m (tB6+j))
    (W' := Unified.Emit.lane q) (fun j hj => read j (by
      have total : 6 + lanesOf (blkLens spec76.trBlks) = 34643 :=
        (plan4OutFacts_of_ok out_ok).hTot
      omega))
  have sig : sigOf (rd m) (tB6+34643) = sigOf (Unified.Emit.lane q) 34643 := by
    apply sigOf_congr
    intro j hj
    rw [Nat.add_assoc]
    exact read _ (by omega)
  unfold child stackPacket
  rw [tr,sig]

attribute [local irreducible] semXIR nodeOut stackPacket packetWitness stackWitness Bridge.unpack stackPacked
set_option maxHeartbeats 600000 in
theorem finish_sem (T : Tup E2 4) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (empty : s.o = #[])
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    {vs : SProg} {vk c : Digest}
    (ok : Rel (accV vs vk) c (stackWitness (Bridge.unpack (stackPacked T)))) :
    decodeWit (semXIR I finish s).o.toList = some (stackWitness (Bridge.unpack (stackPacked T))) := by
  let a := semXIR I (normalization 0) s
  let z := semXIR I Move.install a
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hz',read⟩ := Move.install_sem T I a ha size data
  have no : z.o = #[] := by
    unfold z a
    rw [sem_o _ _ _ (Move.install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  have eq := node_sem I z hz' tB6 (tB6+34643) (by decide)
    (by change tB6 + 34643 < 2^40; decide) (by decide) (by decide)
  rw [binding,packet_of_install z.M _ read,no,Array.toList_empty,List.nil_append] at eq
  rw [finish,semXIR_seq,semXIR_seq,Encode.emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6+34643)) z).o.toList = _
  rw [eq,← stackWitness]
  exact decodeWit_witWords _ (fits_of_rel ok)

end Packed674.Columns14.PublicTagged
