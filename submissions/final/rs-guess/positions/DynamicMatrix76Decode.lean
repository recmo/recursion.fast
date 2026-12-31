import DynamicMatrix76Mark

namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def coeffOf (i : Nat) (h : i < 11137) : Coeff :=
  if _ : i < 44 then .digest ⟨i/4,by omega⟩ ⟨i%4,by omega⟩
  else if _ : i < 757 then
    let j : Fin 31 := ⟨(i-44)/23,by omega⟩
    if _ : (i-44)%23 = 0 then .first j
    else if _ : (i-44)%23 < 16 then .column j ⟨(i-44)%23-1,by omega⟩
    else .high j ⟨(i-44)%23-16,by omega⟩
  else
    let j : Fin 20 := ⟨(i-757)/519,by omega⟩
    if _ : (i-757)%519 = 0 then .second j
    else .final j ⟨(i-757)%519-1,by omega⟩

def offsetOf (i : Nat) (h : i < 1756) : Offset :=
  if _ : i < 1116 then
    .first ⟨i/36,by omega⟩ ⟨i%36/4,by omega⟩ ⟨i%36%4,by omega⟩
  else
    .second ⟨(i-1116)/32,by omega⟩ ⟨(i-1116)%32/4,by omega⟩ ⟨(i-1116)%32%4,by omega⟩

theorem coeffOf_index (i : Nat) (h : i < 11137) : (coeffOf i h).index = i := by
  unfold coeffOf
  split_ifs <;> simp only [Coeff.index] <;> omega

theorem offsetOf_index (i : Nat) (h : i < 1756) : (offsetOf i h).index = i := by
  unfold offsetOf
  split <;> simp only [Offset.index] <;> omega

def markOf : Raw → Mark
  | .constant e => .fixed e
  | .variableWord p =>
    let o : Fin 4 := ⟨p.base.o%4,by omega⟩
    let x : Fin 1048576 := ⟨p.base.x%1048576,by omega⟩
    if p.field = 0 then .route o x p.base.y p.base.c (offsetOf (p.idx%1756) (by omega))
    else if p.field = 1 then .real o x p.base.y (coeffOf (p.idx%11137) (by omega))
    else .imag o x p.base.y (coeffOf (p.idx%11137) (by omega))

theorem markOf_encode (v : Values) (r : Raw) (ok : r.good = true) : (markOf r).encode.apply v = r.apply v := by
  cases r with
  | constant => rfl
  | variableWord p =>
    rcases p with ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩
    simp only [Raw.good,Bool.and_eq_true,validPatch,plain,decide_eq_true_eq] at ok
    simp only [markOf,Nat.mod_eq_of_lt (by omega : o < 4),Nat.mod_eq_of_lt (by omega : x < 1048576)]
    have hf : field = 0 ∨ field = 1 ∨ field = 2 := by omega
    rcases hf with rfl | rfl | rfl
    · have h : i < 1756 := ok.1.2
      simp only [ite_true,Mark.encode,offsetOf_index,Nat.mod_eq_of_lt h]
    · have h : i < 11137 := ok.1.2
      have hb : b = 0 := by simpa using ok.2
      subst b
      simp [Mark.encode,coeffOf_index,Nat.mod_eq_of_lt h]
      rfl
    · have h : i < 11137 := ok.1.2
      have ha : a = 0 := by simpa using ok.2
      subst a
      simp [Mark.encode,coeffOf_index,Nat.mod_eq_of_lt h]
      rfl

theorem from_raw (v : Values) {s : Inputs} {t : Template} (ok : s.accepts t = true) :
    (s.terms.map markOf).map (fun m => m.encode.apply v) = s.terms.map (Raw.apply v) := by
  simp only [Inputs.accepts,Bool.and_eq_true] at ok
  rw [List.map_map]
  exact List.map_congr_left fun r hr => markOf_encode v r (List.all_eq_true.mp ok.1.2 r hr)

end Trial.Entry.DynamicMatrix.Child
