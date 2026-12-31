import OpeningTrace76Openings

-- Adapt the release reader lemmas to the recovered public multipath.
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

open Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery Columns14 Machine
open scoped Classical
noncomputable section

section
variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
theorem Evidence.keeps (ev : Evidence l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih => exact fun s h => ih _ (collect_mem s h _ _)

theorem Evidence.at_pos (ev : Evidence l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (l.point p).runLog L = some x ∧ Wire.readRow l cs poly x c = some (row,c') ∧
      Opened l root L p row ∧ ∀ s ∈ (Wire.collect l cs x row #[]).toList, s ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_,_,_,_,pt,read,opened,fun s hs => Evidence.keeps rest s ?_⟩
      unfold Wire.collect at hs ⊢
      split <;> simp_all
    · exact ih hp

end
theorem sampled {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Fin (sites l) → Word) (P : E2[X])
    (consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence l root L cs poly ps u rows out)
    (early : l ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : Fin (sites l), j.val ∈ ps → ∃ row,
      Opened l root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)) := by
  intro j hj
  obtain ⟨z,row,c,c',pt,read,opened,mem⟩ := Evidence.at_pos ev _ hj
  refine ⟨row,opened,?_⟩
  have hz : (⟨z.toUInt64⟩ : FK) = RowFold.pointK (x j) := by
    rw [consistent j z pt]
    simp [RowFold.pointK,Nat.toUInt64]
  by_cases h : l = .last
  · rw [h] at read
    obtain ⟨wire,rest⟩ := read_last read
    rw [hz] at rest
    exact (BEEP.restore_eq rest).trans (last h _)
  · let ptK := RowFold.pointK (x j)
    let s := Sample.mk (FE2.ofK ptK) [] (foldRow ptK cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val)))
    have eq := early h s (mem s (by simp [Wire.collect,h,hz,s,ptK]))
    change RowFold.result (x j) cs row = P.eval (FE2.ofK ptK).toE2 at eq
    rw [FE2.toE2_ofK] at eq
    exact eq


theorem Evidence.bound {l : Layer} {root : Digest} {L : Log} {cs : Pairs} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (ev : Evidence l root L cs poly ps u rows out) : ∀ i ∈ ps, i < sites l := by
  intro i hi
  obtain ⟨_,_,_,_,_,_,op,_⟩ := ev.at_pos _ hi
  exact op.1

end

end Trial.Entry.Opening.Trace.Auth
