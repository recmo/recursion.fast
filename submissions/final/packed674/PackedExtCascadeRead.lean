import PackedExtCascadeFrame

namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}

open Multiproof.TruncatedMerkle

def prefixReader (r : Reader c π L) (i : Fin L.length) (h : i.val+1 < L.length) :=
  {r with cutoff := i.val+1, hc := h}

structure Start (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  carry : Carry (k.val+1) k.val r e M
  points : Points k L M

structure Loaded (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : Carry k.val k.val r e M
  points : Points k L M
  staged : Staged k u root M
  high : ∀ i < highCount k, rdE2 M (highBase k+2*i) = highE p i

def OutputFrame (M N : Mem) :=
  ∀ z, Decoder.outputBase ≤ z → z < 2^33+2^30 → rd N z = rd M z

theorem OutputFrame.decoded {l : Fin 3} {T : Tup E2 4} (f : OutputFrame M N)
    (h : DecodedAt l T M) : DecodedAt l T N := by
  intro a ha j hj
  have b : Decoder.outputBase ≤ Decoder.destination l a + j ∧
      Decoder.destination l a + j < 2^33+2^30 := by
    fin_cases l <;> simp [Decoder.outputBase,Decoder.destination,Samples.degree,Recovery.degree] at hj ⊢ <;> omega
  unfold rdK
  rw [f _ b.1 b.2]
  exact h a ha j hj

theorem scan_layer (k : Fin 3) (s : St) (inv : X.Inv s.M) (hp : π.size < 2^64)
    (a : Carry (k.val+1) (k.val+1) r e s.M) :
    let t := semXIR (crTape c π L) (scan k.val) s
    X.Inv t.M ∧ Start k r e t.M ∧ OutputFrame s.M t.M := by
  have f := fun z (h : AwayFrom k.val z) => scan_frame (crTape c π L) s inv a.mem k.isLt h
  have b : DomainLog.base k.val + 2^24 ≤ headerAddr 0 ∧
      headerAddr 0 ≤ challenge 0 0 ∧ headerAddr 0 ≤ XB.mem6B ∧
      pLSlot < DomainLog.base k.val ∧ headerAddr 0 ≤ Decoder.outputBase ∧
      regs ≤ Decoder.outputBase := by fin_cases k <;> decide
  refine ⟨inv_sem _ (scan_static _).1 inv,⟨a.keep le_rfl (by omega) (size_sem ..) ?_,
    scan_exact r hp r.unique s inv a.mem (a.clear k (by omega))⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt k.isLt.le).1
    unfold Held at hz
    exact f z ⟨hr,by omega⟩
  · intro z hz _
    exact f z ⟨by omega,.inr (by omega)⟩

theorem read_layer {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : RootBytes k π root) (high : HighBytes k π p) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : Start k r e s.M) :
    let t := semXIR (crTape c π L) (stageInputs k) s
    X.Inv t.M ∧ Loaded k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := stageInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ DomainLog.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (stageInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (df.points k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

end Packed674.Machine.Cascade
