import DynamicMatrix76Index
import RowPermutation
import PhysicalBridge

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def decode (e : FE2 × Nat) : EntT := unpackEntry (e.2,e.1.re,e.1.im)

def generated (q : Program) (ly : Lay) :=
  (V.rowsKG q ly).toList.map decode

theorem decode_key (e : EntT) (ho : e.o < 4) (hx : e.x < 1048576) :
    decode (keyE e) = e := by
  have eq : ((keyE e).2,(keyE e).1.re,(keyE e).1.im) = packEntry e := by
    unfold keyE EntT.idxE packEntry
    change (e.o + 4*(e.x+1048576*e.y),e.c.re,e.c.im) = _
    congr 1; omega
  rw [decode,eq,roundtrip _ ho hx]

theorem generated_perm (q : Program) (ly : Lay) (ok : ly.Ok q) :
    (generated q ly).Perm (Ty.entsE q ly) := by
  have eq := Packed674.Compact.any_row_sum q ly (fun x => ({x} : Multiset EntT))
  rw [Packed674.Compact.singleton_sum,Packed674.Compact.singleton_sum] at eq
  have perm : ((rowIs q ly).flatMap (rowE q ly)).Perm (Ty.entsE q ly) := Quotient.exact eq.symm
  rw [generated,V.rowsKG_eq,V.rowsK_toList _ _ ok,List.map_map]
  apply (perm.map (decode ∘ keyE)).trans
  apply List.Perm.of_eq
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id ..)
  intro e he
  obtain ⟨ho,hx,_⟩ := Ty.entsE_fit q ly ok e he
  exact decode_key e ho hx

noncomputable def words (z : Sparse.Memory) : Nat → FK := fun i => FK.ofBF64 (z i)

theorem wiring (q : Program) (ly : Lay) (ok : ly.Ok q)
    (z : Sparse.Memory) (sat : ∀ i, Sparse.row (formRows (generated q ly)) i z = 0) :
    WiringRelE q ly (words z) := by
  have same : Packed674.Shared.table (generated q ly) z = Packed674.Shared.table (Ty.entsE q ly) z := by
    funext k i
    exact ((generated_perm q ly ok).map _).sum_eq
  let cols : Columns := fun i => [i]
  have bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars := by
    intro i hi j hj
    have : j = i := by simpa [cols] using hj
    exact this ▸ hi
  have sub : Packed674.Compact.Matrix.substitute cols (Ty.entsE q ly) = Ty.entsE q ly := by
    simp [Packed674.Compact.Matrix.substitute,cols]
  have restoreZ : Packed674.Compact.Matrix.restore cols z = words z := by
    funext i; simp [Packed674.Compact.Matrix.restore,cols,words]
  apply wiringRelE_of_zeroOn q ly ok
  rw [zeroOnF_nil]
  intro i hi
  have h := sat i
  rw [form_delta,same,rawDelta] at h
  have wire (k : Nat) (hk : k < 3) : Packed674.Shared.table (Ty.entsE q ly) z k i = colE q ly (words z) k i :=
    by simpa only [sub,restoreZ] using base_table cols bound q ly ok z k i hk hi
  rw [wire 0 (by decide),wire 1 (by decide),wire 2 (by decide)] at h
  rw [← zeroGE_bits q ly _ hi]
  simpa only [zeroGE,zfinE,vals3,List.getD_cons_zero,List.getD_cons_succ,mleXE_bits hi] using h

end Trial.Entry.DynamicMatrix.Child
