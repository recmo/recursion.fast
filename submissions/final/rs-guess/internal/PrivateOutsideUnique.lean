import PrivateOutsideRows

namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

variable {k : Fin 3} {L : Log} {pi : Proof} {c : Digest} {T U : Tup E2 4}
  {p q : Array FE2} {b d : BEEP.Block} {P Q : E2[X]}

private theorem root_unique {x y : Digest}
    (a : JointInput.RootBytes k pi x) (h : JointInput.RootBytes k pi y) : x = y := by
  obtain ⟨⟨u,uf,uk,_,rfl⟩⟩ := a
  obtain ⟨⟨v,vf,vk,_,rfl⟩⟩ := h
  simp only [Wire.seedRoot,uf,vf,uk,vk]

private theorem high_unique (a : PolyLog.Source k pi L p) (h : PolyLog.Source k pi L q) :
    ∀ i < JointInput.highCount k, highE p i = highE q i := by
  unfold PolyLog.Source at a h
  split at a
  next hk =>
    subst k
    rw [ite_eq_left rfl] at h
    obtain ⟨_,nd,j,_,jtag,aj⟩ := a
    obtain ⟨_,_,u,_,utag,au⟩ := h
    have eq : L[j.val].2 = L[u.val].2 :=
      Vector.toArray_injective (congrArg ByteArray.data (jtag.symm.trans utag))
    have same : j = u := by
      apply Fin.ext
      apply (nd.getElem_inj_iff (hi := by simp) (hj := by simp)).mp
      simpa only [List.getElem_map] using eq
    subst u
    exact fun i hi => (aj i hi).symm.trans (au i hi)
  next hk =>
    rw [ite_eq_right hk] at h
    exact fun i hi => (a.data i hi).symm.trans (h.data i hi)

private theorem challenges_unique {v : Proof} {i : Nat} {s t : Array (FE2 × FE2)}
    (a : SharedChain.Captured L v i s) (h : SharedChain.Captured L v i t) : s = t := by
  apply Array.ext
  · exact a.1.trans h.1.symm
  intro j hj hk
  let l : Fin 4 := ⟨j,by rw [← a.1]; exact hj⟩
  obtain ⟨u,v,hu,hv,eu,ev⟩ := a.2 l
  obtain ⟨x,y,hx,hy,ex,ey⟩ := h.2 l
  cases Option.some.inj (hu.symm.trans hx)
  cases Option.some.inj (hv.symm.trans hy)
  have both : s[j]! = t[j]! :=
    Prod.ext (FE2.toE2_injective (eu.symm.trans ex)) (FE2.toE2_injective (ev.symm.trans ey))
  rwa [getElem!_pos s j hj,getElem!_pos t j hk] at both

private theorem layer_unique (a : TrialLayerFacts pi L k b p P T)
    (h : TrialLayerFacts pi L k d q Q U) (same : b.challenges = d.challenges)
    (poly : (∀ i < JointInput.highCount k, highE p i = highE q i) → P = Q) : T = U := by
  obtain ⟨j,r,x,root,high,entry,ma⟩ := a
  obtain ⟨u,s,y,root',high',entry',mb⟩ := h
  have eq := root_unique root root'
  subst s
  obtain ⟨_,_,query⟩ := entry'.query
  have ix := entry.unique u (congrArg Prod.snd query)
  subst u
  rw [same,poly (high_unique high high')] at ma
  exact ma.unique mb

private theorem full_unique (s : Nat) (lo : Nat → E2)
    (high : ∀ i < 4, highE p i = highE q i) : full s lo p = full s lo q := by
  unfold full Basis.message
  refine sum_congr rfl fun i hi => ?_
  have bound := mem_range.mp hi
  unfold splitInput
  split
  · rfl
  · rw [high _ (by omega)]

-- Work backwards from the uniquely tagged terminal polynomial. At
-- each earlier layer the already recovered message fixes its low part.
theorem TrialFacts.unique {e f : BEEP.Execution} {A B C D : Tup E2 4}
    (a : TrialFacts c pi L e T A B) (h : TrialFacts c pi L f U C D) : T = U := by
  have same (i : Fin 3) : blocks e i = blocks f i :=
    challenges_unique (a.history i) (h.history i)
  have last : B = D := by
    refine layer_unique a.last h.last (same 2) ?_
    intro high
    rw [Packed674.Columns14.terminal_eq,Packed674.Columns14.terminal_eq]
    unfold Basis.message
    refine sum_congr rfl fun i hi => ?_
    rw [high i (mem_range.mp hi)]
  subst D
  have middle : A = C := layer_unique a.middle h.middle (same 1) (full_unique _ _)
  subst C
  exact layer_unique a.first h.first (same 0) (full_unique _ _)

end
end Packed674.Columns14.Input
