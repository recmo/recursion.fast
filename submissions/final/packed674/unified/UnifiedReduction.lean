import UnifiedProgram

namespace Packed674.Unified
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6 Lvm6.Inner4Ary Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
open Lvm6.Inner4Ary.Whir4Ext (ε4 z2Of4)
set_option autoImplicit false
set_option maxHeartbeats 1500000

def typedOK (x : Hdr4) (q : Stack) :=
  TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay true x.accIn.1 x.accIn.2
    (z2Of4 layLeaf4 layPure4 true x q)

def nodeOK (x : Hdr4) (q : Stack) := SGoodInner4 true q ∧ typedOK x q

def jointOK (x y : Hdr4) (q : Stack) :=
  Lvm6.K.TreeOkG 18 (region 21 true q) y.h ∧ nodeOK x (region 21 false q)

def checks (r : Reduction) (q : Stack) :=
  r.1.Holds 21 q ∧ ∀ c ∈ r.2, c.Holds 21 q

def formed (r : Reduction) (n : ℕ) :=
  r.1.pt.length = 21 ∧ r.2.length = n ∧ ∀ c ∈ r.2, c.Multiaffine 21

def tied (c0 : List StackClaim6) (h : List Ev) :=
  c0 = [claim0_1 h, claim0_2 h] ∧ ∀ c ∈ c0, c.Multiaffine 22

theorem tied_append {c0 : List StackClaim6} {h : List Ev} (hp : pinned4 h)
    (ht : tied c0 h) (l : List Ev) : tied c0 (h ++ l) := by
  unfold tied
  rw [claim0_1_append hp.1, claim0_2_append hp.1]
  exact ht

/-- All 50 stack claims and both bit-slice claims terminate in one opening.
    The two out-of-domain claims restore membership in the pinned list. -/
noncomputable def final_reduction (c0 : List StackClaim6) (t s : Reduction) (ty : List StackClaim6) :
    Spec (finish (slices t s) (claims c0 t s ty))
      (fun h => (commits h).length = 1 ∧ tied c0 h ∧ formed t 12 ∧ formed s 32 ∧
        ty.length = 4 ∧ (∀ c ∈ ty, c.Multiaffine 21) ∧
        Doomed (view false (fun q => checks t (region 21 true q)))
          (fun q => (∀ c ∈ ty, c.Holds 21 q) ∧ checks s q) h)
      (fun b _ => b = false) ε4 0 0 := by
  by_cases shape : c0.length = 2 ∧ (∀ c ∈ c0, c.Multiaffine 22) ∧ formed t 12 ∧
      formed s 32 ∧ ty.length = 4 ∧ ∀ c ∈ ty, c.Multiaffine 21
  swap
  · exact Spec.dead.mono (fun _ ⟨_, ⟨hc, hm⟩, ht, hs, hn, hy, _⟩ =>
      shape ⟨by rw [hc]; rfl, hm, ht, hs, hn, hy⟩) (fun _ _ h => h) le_rfl zero_le le_rfl
  obtain ⟨n0,m0,⟨lt,nt,mt⟩,⟨ls,ns,ms⟩,ny,my⟩ := shape
  have n : (claims c0 t s ty).length = 50 := by simp [claims,n0,nt,ns,ny]
  have len : ∀ c ∈ slices t s, c.pt.length = 22 := by
    simp [slices, extendSlice, lt, ls]
  have ma : ∀ c ∈ claims c0 t s ty, c.Multiaffine 22 := by
    intro c hc
    simp only [claims, List.mem_append, List.mem_map] at hc
    rcases hc with (h | ⟨d,hd,rfl⟩) | ⟨d,hd,rfl⟩
    · exact m0 c h
    · exact extend_multiaffine 21 true d (mt d hd)
    · exact extend_multiaffine 21 false d (hd.elim (ms d) (my d))
  refine (finish_spec _ _ rfl len ma (by rw [n]; decide)).mono ?_
    (fun _ _ h => h) le_rfl le_rfl le_rfl
  rintro h ⟨hl, ⟨hc,_⟩, _, _, _, _, hd⟩
  refine ⟨hl, ?_⟩
  rintro q hq ⟨sl, st⟩
  have initial : ∀ c ∈ c0, c.Holds 22 q := fun c hmem =>
    st c (List.mem_append_left _ (List.mem_append_left _ hmem))
  have mem : q ∈ cands4 h := ⟨hq, initial _ (by rw [hc]; simp), initial _ (by rw [hc]; simp)⟩
  have low : ∀ c ∈ s.2 ++ ty, c.Holds 21 (region 21 false q) := fun c hmem =>
    (claim_region 21 false c q).mp (st _ (List.mem_append_right _ (List.mem_map_of_mem hmem)))
  apply (view_doom _ _ _ _).mp hd q mem
  exact ⟨⟨fun c hy => low c (List.mem_append_right _ hy),
      (slice_region 21 false s.1 ls q).mp (sl _ (by simp [slices])),
      fun c hs => low c (List.mem_append_left _ hs)⟩,
    (slice_region 21 true t.1 lt q).mp (sl _ (by simp [slices])),
    fun c ht => (claim_region 21 true c q).mp (st _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem ht))))⟩

noncomputable def reductions_spec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (x y : Hdr4) (c0 : List StackClaim6) :
    Spec (reductions x y c0)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧ tied c0 h ∧ Doomed cands4 (jointOK x y) h)
      (fun b _ => b = false) ε4 0 0 := by
  refine (((tree_spec (fun q => nodeOK x (region 21 false q)) y).mono
    (fun h ⟨hl, hp, _, hd⟩ => ⟨hl,hp,(view_doom _ _ _ h).mpr hd⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h)
    (fun _ l _ ⟨_, hp, hc, _⟩ _ _ => tied_append hp hc l)).bind' fun t => ?_
  let keep := fun q => checks t (region 21 true q)
  refine (((sponge_spec keep true x (typedOK x)).mono
    (fun h ⟨⟨hl,hp,_,_,_,hd⟩,_⟩ => ⟨hl,hp,(view_doom _ _ _ h).mpr
      (Doomed.mono ((view_doom _ _ _ h).mp hd) fun _ ⟨hn,ht⟩ => ⟨ht,hn⟩)⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h ∧ formed t 12)
    (fun _ l _ ⟨⟨_,hp,lt,nt,mt,_⟩,hc⟩ _ _ => ⟨tied_append hp hc l,lt,nt,mt⟩)).bind' fun s => ?_
  refine (((typed_spec keep hSL hSP true x (checks s)).mono
    (fun _ ⟨⟨hl,hp,_,_,_,hd⟩,_⟩ => ⟨hl,hp,Doomed.mono hd fun _ ⟨ht,hs⟩ => ⟨hs,ht⟩⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl).traceAnd
    (fun _ h => tied c0 h ∧ formed t 12 ∧ formed s 32)
    (fun _ l _ ⟨⟨_,hp,ls,ns,ms,_⟩,hc,ht⟩ _ _ => ⟨tied_append hp hc l,ht,ls,ns,ms⟩)).bind' fun ty => ?_
  exact (final_reduction c0 t s ty).mono
    (fun _ ⟨⟨hl,_,ny,my,hd⟩,hc,ht,hs⟩ => ⟨hl,hc,ht,hs,ny,my,hd⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end Packed674.Unified
