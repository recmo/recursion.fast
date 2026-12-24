import PackedCharts
import PackedFoldRow
import PackedRestore

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

-- Pull the good polynomial back on the full injective domain. Only
-- the chosen samples have to agree with the final folded polynomial.
theorem restrict_four {n m d : Nat} (D : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (dom : Fin m ↪ K) (small : Fin m → ByteArray)
    (B : Tup E2 4 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) (U : Tup E2 0)
    (hd : DegLE d U)
    (good : ¬ pulls D (m := 0) A d 0 4 (cs.toList.map roundOf) (lanesWord rows) B U)
    (hit : ∀ j, ∃ i, D i = extension dom j ∧ rows i = small j ∧
      i ∈ agree D U (foldsQ D (m := 0) 4 (cs.toList.map roundOf) (lanesWord rows))) :
    ∃ T : Tup E2 4, DegLE d T ∧ ¬ B T ∧
      (univ \ agree (extension dom) (lanesPoly T) (values small)).card ≤ 4 := by
  choose ix hx hy ha using hit
  let pick : Fin m ↪ Fin n := ⟨ix,fun a b e =>
    (extension dom).injective ((hx a).symm.trans ((congrArg D e).trans (hx b)))⟩
  have lift := four_lift D rows d B A cs
  have sub : univ.map pick ⊆ agree D U
      (foldsQ D (m := 0) 4 (cs.toList.map roundOf) (lanesWord rows)) := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact ha j
  obtain ⟨T,ht,miss,hb⟩ := lift U (univ.map pick) 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  refine ⟨T,ht,hb,?_⟩
  rw [lanes_agree,← card_map pick]
  refine le_trans (card_le_card ?_) miss
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  refine mem_sdiff.mpr ⟨mem_map.mpr ⟨j,mem_univ _,rfl⟩,fun hg => (mem_sdiff.mp hj).2 ?_⟩
  apply (mem_agree _ _ _ _).mpr
  intro b
  have he := (mem_agree _ _ _ _).mp hg b
  change (T b).eval (D (ix j)) = FE2.toE2 (readE (rows (ix j)) _) at he
  rw [hx,hy] at he
  exact he

variable {c : Digest} {π : Proof} {L : Log}

theorem load_recover (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Position k → Word) (ok : Position k → Bool) (data : Position k → ByteArray)
    (probe : Fin 3 → XIR) (safe : Rows.SafeProbe (probe k))
    (valid : Rows.ProbeOk x ok (crTape c π L) s.M (probe k))
    (hr : ¬ Repeats 16 x) (S : Finset (Position k)) (loss : Nat)
    (miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ S.card)
    (opened : ∀ i, ok i = true →
      (tree k).Reads r root i.val (data i))
    (B : Tup E2 4 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) (U : Tup E2 0)
    (count : cs.size = 4) (hd : DegLE (Recovery.degree k) U)
    (good : ∀ R ∈ Charts.choices x, ¬ pulls (Charts.domain x) (m := 0) A
      (Recovery.degree k) 0 4 (cs.toList.map roundOf) (lanesWord (Charts.rows x data R)) B U)
    (hit : ∀ j, ok j = true → ∃ z : FK, embed (x j) = Quad.C z.toBF64 ∧
      (U lane0).eval (embed (x j)) =
        (foldRow z cs (Array.ofFn fun b : Fin 16 => readE (data j) (16*b.val))).toE2) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  let I := crTape c π L
  let v := semXIR I (.seq (Rows.collect k (probe k)) (restore k)) s
  obtain ⟨hv,f,pos,dom,hp,input⟩ := select_batch k r root s hs stage x ok data _ safe valid hr S loss miss enough opened
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hp i).2.2.trans ((congrArg wK e).trans (hp j).2.2.symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := Charts.domain x
  let rows := Charts.rows x data R
  obtain ⟨T,ht,hb,err⟩ := restrict_four D rows dom (fun j => data (pos j)) B A cs U hd (good R hR)
    (fun j => by
      obtain ⟨i,hi,he⟩ := chosen j
      obtain ⟨z,hz,hval⟩ := hit _ (hp j).1
      refine ⟨i,hi.trans (congrArg (algebraMap K E2) (hp j).2.2.symm),he,?_⟩
      change D i = _ at hi
      change rows i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b,← packed_fold D rows i z (hi.trans hz) cs count,he,hi]
      exact hval)
  obtain ⟨hi,g,hvals⟩ := batch_decode input v hv rfl dom (fun j => (hp j).2.1)
    (lanesPoly T) (fun b => ht (PackedTable.laneIndex.symm b)) err
  simp only [v,I,semXIR_seq,stage.base,stage.slot] at hi g hvals
  simp only [load,semXIR_seq]
  exact ⟨hi,fun z hz => (g z hz).trans (f z hz),T,ht,hb,hvals⟩

end
end Packed674.Machine
