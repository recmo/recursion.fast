import PackedExtBasis

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir
open Samples (degree width)
open Decoder (destination)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def bits (l : Fin 3) : Nat := if l = 0 then 15 else if l = 1 then 11 else 7
def dim (l : Fin 3) := 2^bits l
def buffer (l : Fin 3) := 2^33+2^28+l.val*2^20
def slot (l : Fin 3) (k : Nat) := buffer l+k*dim l
def HasTable (M : Mem) := ∀ v < 16, ∀ i < 16,
  rdK M (tableBase+16*v+i) = (wRow Lvm6.Subfield32.point 16 v).getD i 0

theorem limits (l : Fin 3) :
    bits l ≤ 16 ∧ dim l ≤ degree l+1 ∧ degree l+1 < 2^64 ∧
    regs ≤ destination l 0 ∧ destination l (width l) ≤ tableBase ∧
    tableBase+256 ≤ buffer l ∧ slot l (width l) < XB.mem6B := by
  fin_cases l <;> decide

theorem slot_mono (l : Fin 3) {i j : Nat} (h : i ≤ j) :
    slot l i ≤ slot l j := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem slot_step (l : Fin 3) (k : Nat) : slot l (k+1) = slot l k + dim l := by
  unfold slot; rw [Nat.succ_mul,Nat.add_assoc]

def convert (l : Fin 3) (k : Nat) : XIR :=
  .seq (grid (destination l k) (degree l+1) (slot l k) (dim l))
    (butterfly (bits l) tableBase (slot l k))

def conversionCost (l : Fin 3) :=
  31+dim l*(1902+24*(degree l+1))+bits l*(291*2^(bits l-1)+23)

theorem convert_static (l : Fin 3) (k : Nat) :
    WF (convert l k) ∧ NoLoopT (convert l k) ∧ hasOut (convert l k) = false ∧
    sizeIR (convert l k) = 2064 ∧ (∀ t, cost (convert l k) t = conversionCost l) ∧
    ∀ z, 202 < z → ¬ Writes (convert l k) z := by
  obtain ⟨hl,hm,hn,_⟩ := limits l
  obtain ⟨aw,al,ao,az,ac,af⟩ := grid_static (destination l k) _ (slot l k) _ hn (hm.trans_lt hn)
  obtain ⟨hw,hh,ho,hz,hc,hf⟩ := butterfly_static _ tableBase (slot l k) hl
  refine ⟨⟨aw,hw⟩,⟨al,hh⟩,?_,?_,?_,?_⟩
  · simp [convert,hasOut,ao,ho]
  · rw [convert,sizeIR,az,hz]
  · intro t; rw [convert,cost,ac,hc,conversionCost]; omega
  · intro z h; exact not_or.mpr ⟨af z (by omega),hf z h⟩

theorem convert_sem (l : Fin 3) (k : Nat) (hk : k < width l)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hw : HasTable s.M) (P : K[X]) (hd : P.natDegree ≤ degree l)
    (hc : ∀ j ≤ degree l, rdK s.M (destination l k+j) = P.coeff j) :
    let t := semXIR I (convert l k) s
    Inv t.M ∧ (∀ i < dim l, rdK t.M (slot l k+i) =
      coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun j => P.eval (Lvm6.Subfield32.point j)) i) ∧
    (∀ z, regs ≤ z → (z < slot l k ∨ slot l (k+1) ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  obtain ⟨hl,_,_,hp,hq,ht,he⟩ := limits l
  have ha := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
  have hb := (Decoder.dest_mono l (Nat.succ_le_of_lt hk)).trans hq
  rw [Decoder.dest_step] at hb
  have hbase : buffer l ≤ slot l k := Nat.le_add_right _ _
  have bound := (slot_mono l (Nat.succ_le_of_lt hk)).trans_lt he
  rw [slot_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let a := semXIR I (grid (destination l k) (degree l+1) (slot l k) (dim l)) s
  obtain ⟨hi,hy,hf⟩ := grid_sem (destination l k) (degree l+1) (slot l k) (dim l)
    I s hs ha (by omega) (by omega) (by omega) P (by omega) (fun j hj => hc j (by omega))
  have wa : HasTable a.M := by
    intro v hv i hi'
    have low : 189 < tableBase := by decide
    exact (congrArg wK (hf (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hu,ho,hg,hr⟩ := butterfly_sem (bits l) tableBase (slot l k) I a hi
    (Y := fun j => P.eval (Lvm6.Subfield32.point j)) hl (by decide) (by omega) bound.le size wa hy
  refine ⟨hu,ho,?_,hr.trans (hf 209 (by decide) (.inl (by have := (show 209 < tableBase by decide); omega)))⟩
  intro z hz' h
  rw [slot_step] at h
  exact (hg z hz' h).trans (hf z (by unfold regs at hz'; omega) h)

def transform (l : Fin 3) : Nat → XIR
  | 0 => table
  | k+1 => .seq (transform l k) (convert l k)

theorem transform_static (l : Fin 3) (k : Nat) :
    WF (transform l k) ∧ NoLoopT (transform l k) ∧ hasOut (transform l k) = false ∧
    sizeIR (transform l k) = 3040+2065*k ∧
    (∀ t, cost (transform l k) t = 57176+k*(conversionCost l+1)) ∧
    ∀ z, 202 < z → ¬ Writes (transform l k) z := by
  induction k with
  | zero => simpa [transform] using table_static
  | succ k ih =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := ih
    obtain ⟨aw,al,ao,az,ac,af⟩ := convert_static l k
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
    · simp [transform,hasOut,ho,ao]
    · rw [transform,sizeIR,hz,az]; omega
    · intro t; rw [transform,cost,hc,ac,Nat.succ_mul]; omega
    · intro z hh; exact not_or.mpr ⟨hf z hh,af z hh⟩

open RowFold (rounds)
open Decoder (Recovered)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

def Normalized (l : Fin 3) (P : Nat → K[X]) (M : Mem) (k : Nat) :=
  ∀ i, i < k → ∀ hi : i < width l, ∀ j < dim l, rdK M (slot l i+j) =
    coeffsAt Lvm6.Subfield32.point 16 (bits l) 0 (fun z => (P i).eval (Lvm6.Subfield32.point z)) j

theorem transform_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (P : Nat → K[X]) (hd : ∀ a < width l, (P a).natDegree ≤ degree l)
    (h : Recovered l P s.M (width l)) (k : Nat) (hk : k ≤ width l) :
    let t := semXIR I (transform l k) s
    Inv t.M ∧ HasTable t.M ∧ Normalized l P t.M k ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < tableBase ∨ slot l k ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨_,_,_,hp,hq,ht,_⟩ := limits l
  induction k with
  | zero =>
    obtain ⟨hi,hw,hf,hr⟩ := table_sem I s hs hz
    refine ⟨hi,hw,fun _ hj => False.elim (by omega),hr,?_⟩
    intro z hz' ho
    simp [slot] at ho
    exact hf z hz' (by omega)
  | succ k ih =>
    let a := semXIR I (transform l k) s
    obtain ⟨hi,hw,he,hr,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    have low := hp.trans (Decoder.dest_mono l (Nat.zero_le k))
    have high := (Decoder.dest_mono l hk).trans hq
    rw [Decoder.dest_step] at high
    have coeff (j : Nat) (hj : j ≤ degree l) :
        rdK a.M (destination l k+j) = (P k).coeff j :=
      (congrArg wK (hf (destination l k+j) (by omega) (.inl (by omega)))).trans (h k hk hk j hj)
    have deg : (P k).natDegree ≤ degree l :=
      hd k hk
    obtain ⟨hu,ho,hg,hx⟩ := convert_sem l k hk I a hi size hw _ deg coeff
    have hb : buffer l ≤ slot l k := Nat.le_add_right _ _
    rw [transform,semXIR_seq]
    refine ⟨hu,?_,?_,hx.trans hr,?_⟩
    · intro v hv i hi'
      have hl : regs ≤ tableBase := by decide
      exact (congrArg wK (hg (tableBase+16*v+i) (by omega) (.inl (by omega)))).trans (hw v hv i hi')
    · intro i hik hi' j hj
      by_cases eq : i = k
      · subst i; exact ho j hj
      · have prior := slot_mono l (show i+1 ≤ k by omega)
        rw [slot_step] at prior
        have lo : regs ≤ buffer l := by fin_cases l <;> decide
        have hl : buffer l ≤ slot l i := Nat.le_add_right _ _
        exact (congrArg wK (hg (slot l i+j) (by omega) (.inl (by omega)))).trans
          (he i (by omega) hi' j hj)
    · intro z hz' h'
      have hstep : slot l k ≤ slot l (k+1) := slot_mono l (Nat.le_succ k)
      exact (hg z hz' (by omega)).trans (hf z hz' (by omega))

end Lvm6.Balanced.Basis
