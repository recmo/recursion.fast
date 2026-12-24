import PackedBEEPSqueeze

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

variable {L : Log} {c t : Wire.Cursor}
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
variable {m : Nat}
theorem axes_get (us : List FE2) (j : Fin m) :
    axes m us j = (us.getD j.val 0).toE2 := by
  induction m generalizing us with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => cases us <;> rfl
    | succ i =>
      rw [axes,Fin.cons_succ,ih]
      cases us <;> rfl

theorem axis_val (ds : Draw (m+1)) (j : Fin m) :
    axes m (List.ofFn (val ∘ ds)).tail j = Wire.fieldOf (ds j.succ) := by
  rw [axes_get,List.getD_eq_getElem?_getD,List.getElem?_tail,List.getElem?_ofFn,
    dite_eq_left (Nat.succ_lt_succ j.isLt),Option.getD_some]
  rfl

theorem update_eq (s : Packed674.Sample) (a b advice : FE2) :
    s.step a b advice = updateOne a b advice s := by
  unfold Packed674.Sample.step updateOne
  congr 1
  apply FE2.toE2_injective
  simp only [FE2.toE2_add,FE2.fe2_mul_eq,List.head!_eq_head?_getD,List.headD_eq_head?_getD,
    show (default : FE2) = 0 from rfl]
  ring

def words (v : ByteArray) : Array FE2 :=
  Array.ofFn fun i : Fin 4 => readE v (16*i.val)

def data (ss : Array Packed674.Sample) (v : ByteArray) : RoundData :=
  ⟨ss.toList,fun i => readE v (64+16*i),
    (words v)[0]!.toE2,(words v)[1]!.toE2,(words v)[2]!.toE2,(words v)[3]!.toE2⟩

theorem advance_eq (ss : Array Packed674.Sample) (a b : FE2) (v : ByteArray) :
    (ss.mapIdx fun i s => s.step a b (readE v (64+16*i))).toList =
      advance (data ss v).cs a b (data ss v).advice := by
  rw [Array.toList_mapIdx,List.mapIdx_eq_zipIdx_map]
  simp only [Adaptive.advance,data,update_eq]

theorem fresh_probe (z : Digest) (ds : Draw (m+1)) (s : Packed674.Sample)
    (hz : s.z = val z) (hw : s.weights = List.ofFn (val ∘ ds))
    (i : Fin 1) :
    readIn [s] (packProbes m 1 (fun i => Wire.fieldOf (consDraw z ds (Fin.cast (one_mul _) i))) i) := by
  fin_cases i
  refine ⟨s,by simp,Prod.ext ?_ ?_⟩
  · simp only [packProbes,hz,Fin.cast_mk,Nat.zero_mul]; rfl
  · funext j
    simp only [packProbes,hw,axis_val,Fin.cast_mk,Nat.zero_mul]
    change Wire.fieldOf (consDraw z ds ⟨2+j.val,by omega⟩) = _
    rw [show (⟨2+j.val,by omega⟩ : Fin (m+2)) = j.succ.succ from Fin.ext (by simp; omega),
      consDraw,Fin.cons_succ]

end
end Packed674.BEEP
