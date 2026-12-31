import PublicFinish76
import PublicRun76
import PublicTerminal76
import PublicEmit76
import PublicInstall76

namespace Packed674.Columns14.PublicTagged
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Trial.Entry Trial.Entry.Child76 Trial.Entry.Capture.Sponge
open Move Encode
open Lvm6.CombinedCert Lvm.Bip Lvm.FS
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
theorem prefix_quiet (p : PublicChain.Prefix) : hasOut (Input.PublicBeforeEmit p) = false := by
  let pre := bitPrepare (.seq setLimits (PublicChain.stage p))
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := (PublicChain.stage_static p)
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  have quiet (k : Fin 3) : hasOut (public_level k (indexedIngest
      (public_ingest (Input.stagedSetup pre)) k)) = false := by
    have q := (public_ingest_static (Input.stagedSetup pre) k (setup k).1 (setup k).2).2.1
    have no : hasOut (indexedIngest (public_ingest (Input.stagedSetup pre)) k) = false := by
      unfold indexedIngest
      split <;> simp only [hasOut,(index_static 0).2.1,q,Bool.or_self]
    simp only [public_level,hasOut,no,(PublicScan.scan_static k.val).2.1,
      (Decoder.columns_static k).2.2.1,Bool.or_self]
  unfold Input.PublicBeforeEmit
  simp only [hasOut]
  rw [quiet 2,quiet 1,quiet 0]; rfl

theorem terminal_eq_of_seq (p : PublicChain.Prefix) (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run (public_terminal p finish) s = run finish (run (Input.PublicBeforeEmit p) s) := by
  simp only [public_terminal,public_indexed,public_pipeline,Input.PublicBeforeEmit,seq]

theorem terminal_eq (p : PublicChain.Prefix) (I : Array Word) (s : St) :
    semXIR I (public_terminal p finish) s =
    semXIR I finish (semXIR I (Input.PublicBeforeEmit p) s) :=
  terminal_eq_of_seq p (semXIR I) (semXIR_seq I) s

attribute [local irreducible] semXIR stackWitness Bridge.unpack stackPacked finish public_terminal

theorem public_run_facts {pre : PublicChain.Prefix} {c : Digest} {pi : Proof} {L : Log}
    {e : Input.PublicData} {T₀ T₁ T₂ : Tup E2 4}
    (h : Input.PublicFacts pre c pi L e T₀ T₁ T₂)
    (len : 19638 ≤ pi.size) (clean : ¬FullBad L) (dom : InDomFinal c pi L)
    {vs : SProg} {vk : Digest}
    (rel : Rel (accV vs vk) c (stackWitness (Bridge.unpack (stackPacked T₀)))) :
    let inp := extractorInput c pi L
    decodeWit (semXIR inp.toArray (public_terminal pre finish) (initStFinal inp)).o.toList =
      some (stackWitness (Bridge.unpack (stackPacked T₀))) := by
  have pos : 0 < L.length := by
    obtain ⟨j,_⟩ := h.first
    exact Nat.zero_lt_of_lt j.isLt
  have got := h.run pre len pos clean dom
  let inp := extractorInput c pi L
  let s := semXIR inp.toArray (Input.PublicBeforeEmit pre) (initStFinal inp)
  have size : XB.mem6B ≤ s.M.size := by unfold s; rw [size_sem,initStFinal_size]; omega
  have empty : s.o = #[] := (sem_o _ _ _ (prefix_quiet pre)).trans (initStFinal_o inp)
  dsimp only
  rw [terminal_eq]
  exact finish_sem T₀ inp.toArray s got.1 size empty h.first.degree got.2 rel

end Packed674.Columns14.PublicTagged
