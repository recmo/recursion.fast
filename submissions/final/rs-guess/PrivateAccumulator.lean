import SharedGridTwin

/- Witness experiment only. No change to the entry point or public statement. -/
namespace Packed674.PrivateAccumulator
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V
open Lvm6.Inner4Ary.Ty2 (phiBothE)
set_option autoImplicit false

def src := 2^20 + 65536 + 2048 + 15
def dst := 245799

def redirect (i : Nat) :=
  if src ≤ i ∧ i < src + 90 then dst + (i - src) else i

def move {α : Type} (zero : α) (w : Nat → α) (i : Nat) :=
  if dst ≤ i ∧ i < dst + 90 then w (src + (i - dst))
  else if src ≤ i ∧ i < src + 90 then zero else w i

theorem private_slot {α : Type} (zero : α) (w : Nat → α) (i : Fin 90) :
    move zero w (dst + i.val) = w (src + i.val) ∧ move zero w (src + i.val) = zero := by
  unfold move src dst
  split_ifs <;> first | omega | simp

theorem same_read {α : Type} (zero : α) (w : Nat → α) (i : Nat)
    (fresh : i < dst ∨ dst + 90 ≤ i) :
    move zero w (redirect i) = w i := by
  by_cases h : src ≤ i ∧ i < src + 90
  · have eq := (private_slot zero w ⟨i - src,by omega⟩).1
    rw [redirect, ite_eq_left h]
    simpa only [Nat.add_sub_of_le h.1] using eq
  · rw [redirect, ite_eq_right h, move, ite_eq_right (by omega), ite_eq_right h]

theorem same_terms (w : Nat → FE2) (terms : List (Nat × FE2))
    (fresh : ∀ t ∈ terms, t.1 < dst ∨ dst + 90 ≤ t.1) :
    terms.map (fun t => t.2 * move 0 w (redirect t.1)) =
      terms.map (fun t => t.2 * w t.1) := by
  apply List.map_congr_left
  intro t ht
  rw [same_read 0 w _ (fresh t ht)]

def eval (pt : List FE2) : FE2 :=
  let s := pt.getD 0 0
  let p := TwinRuns.paired (pt.drop 1)
  (1 + s) * p.1 + s * p.2

theorem phi_eq (x : Hdr) (flag : Lvm6.V.flagB = true) (pt : List FE2) (y : FE2)
    (valid : eval pt = y) :
    phiBothE (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay
      (pt.map FE2.toE2) = y.toE2 := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  subst y
  have h0 : Lvm6.Ty.PhiQE (iBdep x).Ti0.Q (iBdep x).Ti0.lay ((pt.map FE2.toE2).drop 1) =
      FE2.toE2 (phiFastPure4 (pt.drop 1)) := by
    rw [← List.map_drop, hi.phi0, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  have h1 : Lvm6.Ty.PhiQE (iBdep x).Ti1.Q (iBdep x).Ti1.lay ((pt.map FE2.toE2).drop 1) =
      FE2.toE2 (phiFastLeaf4 (pt.drop 1)) := by
    rw [← List.map_drop, hi.phi1, Lvm6.Ty.PhiQE, map_tofE2_toE2]
  unfold phiBothE eval
  dsimp only
  rw [TwinRuns.paired_eq, phiFastInner4Pair_eq, ← toE2_getD, h0, h1,
    ← toE2_one', ← toE2_add', ← toE2_mul', ← toE2_mul', ← toE2_add']

def atWord (w : Nat → UInt64) (off j : Nat) : FE2 :=
  ⟨⟨w (off + 2*j)⟩, ⟨w (off + (2*j+1))⟩⟩

def point (w : Nat → UInt64) (off : Nat) := (List.range 44).map (atWord w off)

theorem read_moved (w : Nat → UInt64) (j : Nat) (hj : j ≤ 44) :
    atWord (move 0 w) dst j = atWord w src j := by
  unfold atWord
  rw [(private_slot 0 w ⟨2*j,by omega⟩).1, (private_slot 0 w ⟨2*j+1,by omega⟩).1]

theorem bound_claim (x : Hdr) (flag : Lvm6.V.flagB = true) (w : Nat → UInt64)
    (ok : eval (point (move 0 w) dst) = atWord (move 0 w) dst 44) :
    phiBothE (iBdep x).Ti0.Q (iBdep x).Ti0.lay (iBdep x).Ti1.Q (iBdep x).Ti1.lay
      ((point w src).map FE2.toE2) = (atWord w src 44).toE2 := by
  have eq : point (move 0 w) dst = point w src := by
    apply List.map_congr_left
    intro i hi
    exact read_moved w i (Nat.le_of_lt (List.mem_range.mp hi))
  rw [eq, read_moved w 44 le_rfl] at ok
  exact phi_eq x flag _ _ ok

end Packed674.PrivateAccumulator
