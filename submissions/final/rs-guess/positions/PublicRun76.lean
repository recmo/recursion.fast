import ExtractOpening76Facts
import ExtractOpening76Carry
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
theorem public_rebuild_last (b : Array (FE2 × FE2)) (p : Array FE2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 b s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE p i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 b (BEEP.terminalPoly (terminalPad p 101)) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE p) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h

theorem public_rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (b : Array (FE2 × FE2)) (p : Array FE2) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k b s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE p i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k b (full (shift k) (interleaved l T) p) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k b a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k ≤ 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> revert next <;> decide
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE p i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := build_tables k (interleaved l T) (highE p) I a inv size ch'
    (fun i hi => data i (hi.trans_le dim)) high'
  have hk : k ≠ 2 := by omega
  rw [polynomial_early k hk] at tb
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))

end
end Packed674.Columns14.Input
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning PublicScan
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

variable (pre : PublicChain.Prefix)
def PublicInit14 := XIR.seq logIndex (.seq setLimits (PublicChain.stage pre))

attribute [local irreducible] PublicChain.stage semXIR

theorem PublicInit14_sem (c : Digest) (π : Proof) (L : Log) (s : St) {e : PublicData}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) (hist : PublicCaptured pre c π L e) :
    let t := semXIR (crTape c π L) (PublicInit14 pre) s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 (e.cs 0) t.M ∧ Challenges 1 (e.cs 1) t.M ∧
    Challenges 2 (e.cs 2) t.M ∧ InitFrame s.M t.M := by
  rw [PublicInit14,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := PublicChain.stage_sem pre c π L v hp hq ht hv zv pl len clean prior e.cs hist
  have room : XB.mem6B ≤ (semXIR I (PublicChain.stage pre) v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I (PublicChain.stage pre) v = finalState at room result ⊢
  obtain ⟨hi,ch,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz pos (of_not_not fun h => clean (.inl h))
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,ch 0,ch 1,ch 2,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))

-- The terminal pipeline scans layer 2 before building the sorted index.
-- Its domain survives setup, and the unused domains still have zero flags.
theorem PublicInit14_scan (c : Digest) (π : Proof) (L : Log) {e : PublicData}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) (hist : PublicCaptured pre c π L e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) (PublicInit14 pre) s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 (e.cs 0) t.M ∧ Challenges 1 (e.cs 1) t.M ∧
    Challenges 2 (e.cs 2) t.M ∧
    (∀ j : Opening76Domain.Position 2, JointScan.point t.M 2 j.val = ((Machine.tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (JointScan.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := PublicInit14_sem pre c π L s hp hq ht inv sz len clean pos prior hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (Machine.Cascade.InitFrame.public_points f 2 j).trans ?_,?_⟩
  · refine public_scan_exact r (by unfold outCap at hp; omega) (of_not_not fun h => clean (.inl h)) initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold JointScan.slot JointScan.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ JointScan.slot k.val g + 4 ∧ JointScan.slot k.val g + 4 < base 2 := by
      unfold JointScan.slot JointScan.base; omega
    have hr : regs ≤ JointScan.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : PublicData}
  {k : Fin 3}

structure PublicLoaded14 (k : Fin 3) (r : Reader c π L) (e : PublicData)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : public_Carry k.val k.val r e.cs M
  points : public_Points k L M
  staged : Staged k u root M
  high : ∀ i < PublicInput.highCount k, rdE2 M (highBase k+2*i) = highE p i

theorem PublicRead14 {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : PublicInput.RootBytes k π root) (high : PublicPolyLog.Source k π L p) (entry : PublicRoot (Machine.tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : public_Start k r e.cs s.M) :
    let t := semXIR (crTape c π L) (PublicTagged.bitInputs k) s
    X.Inv t.M ∧ PublicLoaded14 k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := PublicTagged.bitInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ JointScan.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*PublicInput.highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (PublicTagged.bitInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (Machine.Cascade.InitFrame.public_points df k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold public_Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

end Packed674.Columns14.Input
end
/-! ## Layers -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open RowFold (Challenges)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false


variable {c : Digest} {π : Proof} {L : Log} {r u : Reader c π L} {e : PublicData}
  {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]}
  {T : Tup E2 4} {x : Opening76Domain.Position k → Word}

variable (pre : PublicChain.Prefix)
def PublicBeforeEmit : XIR :=
  let loadRows := indexedIngest (public_ingest (stagedSetup (PublicTagged.bitPrepare (.seq setLimits (PublicChain.stage pre)))))
  .seq (Machine.public_level 2 (loadRows 2)) (.seq (Machine.public_level 1 (loadRows 1)) (Machine.public_level 0 (loadRows 0)))

def PublicBody14 (k : Fin 3) := XIR.seq (PublicTagged.bitInputs k) (.seq (rebuild k) (public_decodeLayer k))
def PublicNext14 (k : Fin 3) := XIR.seq (PublicScan.scan k.val) (PublicBody14 k)
def PublicLayers14 := XIR.seq (PublicBody14 2) (.seq (PublicNext14 1) (PublicNext14 0))

theorem PublicMatches.after {s t : St} {p : Array FE2}
    (h : PublicMatches k L (L.take u.cutoff) root cs P T x)
    (a : PublicLoaded14 k r e u root p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k cs P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (public_decodeLayer k) t
    X.Inv w.M ∧ DecodedAt k T w.M ∧ public_Carry k.val k.val r e.cs w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : public_Carry k.val k.val r e.cs t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)

  obtain ⟨ok,frame,atMem⟩ := h.decode t inv st (fun j => (Machine.Cascade.InitFrame.public_points f k j).trans (a.points j)) tb
  exact ⟨ok,atMem,carry.retain (size_sem ..) frame⟩

theorem PublicLast14 (cut : r.cutoff = L.length-1)
    (h : PublicLayerFacts π L 2 (e.cs 2) (e.high 2) (BEEP.terminalPoly (terminalPad (e.high 2) 101)) T)
    (s : St) (inv : X.Inv s.M) (a : public_Start 2 r e.cs s.M) :
    let t := semXIR (crTape c π L) (PublicBody14 2) s
    X.Inv t.M ∧ DecodedAt 2 T t.M ∧ public_Carry 2 2 r e.cs t.M := by
  obtain ⟨j,root,x,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let v := semXIR I (PublicTagged.bitInputs 2) s
  let y := semXIR I (build 2) v
  obtain ⟨ix,loaded,_⟩ := PublicRead14 bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := public_rebuild_last (e.cs 2) (e.high 2) I v ix loaded.carry.mem loaded.carry.last loaded.high
  have hr : rebuild 2 = build 2 := rfl
  simp only [PublicBody14,semXIR_seq,hr]
  exact PublicMatches.after (s := v) (t := y) matched loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))

theorem PublicEarly14 {l : Fin 3} (next : k.val+1 = l.val) (cut : r.cutoff = L.length-1)
    (block : Array (FE2 × FE2)) (tail : Array FE2) (prev : Tup E2 4)
    (h : PublicLayerFacts π L k block tail (full (shift k) (interleaved l prev) tail) T)
    (ch : ∀ M, public_Carry k.val k.val r e.cs M → Challenges k block M)
    (s : St) (inv : X.Inv s.M) (a : public_Carry l.val l.val r e.cs s.M)
    (deg : DegLE (Recovery.degree l) prev) (atMem : DecodedAt l prev s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (PublicNext14 k) s
    X.Inv t.M ∧ DecodedAt k T t.M ∧ public_Carry k.val k.val r e.cs t.M := by
  obtain ⟨j,root,coords,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let x := semXIR I (PublicScan.scan k.val) s
  let y := semXIR I (PublicTagged.bitInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : public_Carry (k.val+1) (k.val+1) r e.cs s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := public_scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := PublicRead14 bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := public_rebuild_after_lower k l next block tail prev I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [PublicNext14,PublicBody14,semXIR_seq,hr]
  exact PublicMatches.after (s := y) (t := z) matched loaded iz (size_sem ..) tb fr

theorem PublicBeforeEmit_layers_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run (PublicBeforeEmit pre) s = run PublicLayers14 (run (PublicInit14 pre) (run (PublicScan.scan 2) s)) := by
  simp only [PublicBeforeEmit,PublicLayers14,PublicNext14,PublicBody14,PublicInit14,Machine.public_level,indexedIngest,public_ingest,
    stagedSetup,PublicTagged.bitPrepare,public_decodeLayer,seq,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte]
  rfl

theorem PublicBeforeEmit_layers (I : Array Word) (s : St) :
    semXIR I (PublicBeforeEmit pre) s = semXIR I PublicLayers14
      (semXIR I (PublicInit14 pre) (semXIR I (PublicScan.scan 2) s)) :=
  PublicBeforeEmit_layers_of_seq pre (semXIR I) (semXIR_seq I) s

theorem PublicFacts.run {T₀ T₁ T₂ : Tup E2 4} (h : PublicFacts pre c π L e T₀ T₁ T₂)
    (len : 19638 ≤ π.size) (pos : 0 < L.length) (clean : ¬FullBad L) (dom : InDomFinal c π L) :
    let inp := extractorInput c π L
    let s := semXIR inp.toArray (PublicBeforeEmit pre) (initStFinal inp)
    X.Inv s.M ∧ DecodedAt 0 T₀ s.M := by
  obtain ⟨hp,hq,ht⟩ := dom
  have prep := PublicInit14_scan pre c π L hp hq ht len clean pos h.prior h.history
  change X.Inv (semXIR (crTape c π L) (PublicBeforeEmit pre) (initStFinal (extractorInput c π L))).M ∧ DecodedAt 0 T₀ (semXIR (crTape c π L) (PublicBeforeEmit pre) (initStFinal (extractorInput c π L))).M
  rw [PublicBeforeEmit_layers,PublicLayers14,semXIR_seq,semXIR_seq]
  dsimp only at prep
  generalize semXIR (crTape c π L) (PublicInit14 pre)
    (semXIR (crTape c π L) (PublicScan.scan 2) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv,⟨r,cut,roots⟩,ch₀,ch₁,ch₂,points,clear⟩ := prep
  have ready : public_Start 2 r e.cs s.M :=
    ⟨⟨(roots 0).mem,fun i _ => roots i,clear,ch₀,ch₁,ch₂⟩,points⟩
  have cap : π.size < 2^64 := by unfold outCap at hp; omega
  obtain ⟨iv₂,d₂,c₂⟩ := PublicLast14 cut h.last s inv ready
  obtain ⟨iv₁,d₁,c₁⟩ := PublicEarly14 (k := 1) (l := 2) rfl cut (e.cs 1) (e.high 1) T₂ h.middle
    (fun _ x => x.middle) _ iv₂ c₂ h.last.degree d₂ cap
  obtain ⟨iv₀,d₀,_⟩ := PublicEarly14 (k := 0) (l := 1) rfl cut (e.cs 0) (e.high 0) T₁ h.first
    (fun _ x => x.first) _ iv₁ c₁ h.middle.degree d₁ cap
  exact ⟨iv₀,d₀⟩

end
end Packed674.Columns14.Input
end
