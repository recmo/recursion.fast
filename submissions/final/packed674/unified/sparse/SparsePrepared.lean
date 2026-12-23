import SparsePlanes

namespace Packed674.Unified.Terminal.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Placement
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def sparseContext (lo hi : List FE2) (vs : Array FE2) : DotContext :=
  let base := dotRunsContext lo hi vs
  ⟨base.low,fun j => base.page (SparsePages.move SparsePages.dst 32 (j%8192))⟩

theorem sparseContext_eq (lo hi : List FE2) (vs : Array FE2) :
    sparseContext lo hi vs = ⟨eqAtFB lo,sparsePage hi vs⟩ := by
  simp only [sparseContext,dotRunsContext_eq,dotContext_eq]
  rfl

theorem sparsePage_eq (hi : List FE2) (vs : Array FE2) (j : Nat) :
    sparsePage hi vs j =
      ∑ q ∈ range 64, pageDot (bitsF q 6) (sparseRow hi vs q) j := by
  let k := j/128%64
  have hk : k < 64 := Nat.mod_lt _ (by decide)
  have he (q : Nat) (hq : q < 64) :
      eqAtFB (bitsF q 6) (j/128) = if k=q then 1 else 0 := by
    rw [eqAtFB_eq,eqAtF_mod (bitsF q 6) (j/128),bitsF_length]
    exact eqAtF_bitsF_lt hq hk (m:=6)
  simp only [pageDot]
  rw [sum_eq_single k]
  · rw [he _ hk,ite_eq_left rfl,one_mul]
    have h := sparseRow_get hi vs k (j%128) (Nat.mod_lt _ (by decide))
    simp only [List.getD_eq_getElem?_getD,Array.getElem?_toList] at h
    rw [Array.getD_eq_getD_getElem?,h,show j%128+128*k=j%8192 by unfold k; omega]
    simp only [sparsePage,Nat.mod_mod]
  · intro q hq hn
    rw [he _ (mem_range.mp hq),ite_eq_right (Ne.symm hn),zero_mul]
  · exact fun hn => absurd (mem_range.mpr hk) hn

def byPages (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ds : List Digest) (cols : Columns) : DotContext → List FE2 → FE2 :=
  let out := ringOutB1F ds
  let cache := Array.ofFn fun k : Fin 32 =>
    (out.1.1.getD (k.val/8) 0 * out.1.2.getD (k.val%8) 0, partPages cols sp o μ k)
  fun ctx lo =>
    let g := prepPages ctx
    scalarCache o ctx lo + out.2 * (∑ i : Fin 4, ∑ j : Fin 8,
      let term := cache[8*i.val+j.val]'(by simp only [cache,Array.size_ofFn]; omega)
      term.1 * term.2 g lo)

theorem byPages_eq (x : Hdr) (sp : KClaimF × KClaimF) (o : Wire.FastResult) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (cols : Columns)
    (lo hi : List FE2) (vs : Array FE2) (hb : sp.1.point.length = 15) (ht : sp.2.point.length = 15) :
    byPages sp o μ ds cols ⟨eqAtFB lo.tail,pageDot hi vs⟩ lo =
      dotPrepared x sp o μ ts ds cols lo hi vs.toList vs := by
  rw [← dotContext_eq,← dotRunsContext_eq]
  have hp : prepPages (dotRunsContext lo.tail hi vs) = prepared lo.tail hi vs := rfl
  have hctx : (prepared lo.tail hi vs).ctx = dotRunsContext lo.tail hi vs := rfl
  simp only [byPages,dotPrepared,Array.getElem_ofFn,hp,hctx,partPages_eq _ _ _ _ _ _ _ _ hb ht]

end Packed674.Unified.Terminal.Grid
