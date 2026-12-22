import PackedProbe
import PackedRowCheck
import PackedPull

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open LeanVM.Protocol.Whir Lvm6.Whir Packed674
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

def raw (b : ByteArray) (i : Nat) := (Layer.little b (8*i) 8).toUInt64.toBitVec

theorem lane_raw (k : Fin 3) (b : ByteArray) (i : Nat) (hi : i < 16) :
    lane k (raw b) i = (readE b (16*i)).toE2 := by
  simp only [lane,source,hi,ite_true,access,raw,Nat.add_zero,
    show 8*(2*i) = 16*i by omega,show 8*(2*i+1) = 16*i+8 by omega]
  rfl

theorem value_fold (z : E2) (j : Nat) (rs : List (Rnd E2))
    (f c : Nat → E2) (h : ∀ i < j, c i = (rs.getD i default).α + (rs.getD i default).β * z) :
    value f c j 0 = Whir.foldRowE (m := 0) z j rs (fun u => f (bitsToNat u)) lane0 := by
  induction j generalizing rs f c with
  | zero => simp [value,Whir.foldRowE,bitsToNat]
  | succ j ih =>
    rw [value_shift,Whir.foldRowE]
    have hc (i : Nat) (hi : i < j) : c (i+1) =
        (rs.tail.getD i default).α + (rs.tail.getD i default).β * z := by
      rw [h _ (by omega),show rs.tail.getD i default = rs.getD (i+1) default by cases rs <;> rfl]
    rw [ih rs.tail _ _ hc]
    refine congrArg (fun g => Whir.foldRowE (m := 0) z j rs.tail g lane0) ?_
    funext u
    rw [Sound.bitsToNat_cons,Sound.bitsToNat_cons,h 0 (by omega),
      show rs.getD 0 default = rs.headD default by cases rs <;> rfl]
    simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.add_comm 1]

def pointK (x : Word) : FK := ⟨UInt64.ofBitVec x⟩

noncomputable def result (x : Word) (cs : Array (FE2 × FE2)) (b : ByteArray) :=
  (foldRow (pointK x) cs (Array.ofFn fun i : Fin 16 => readE b (16*i.val))).toE2

def Challenges (l : Fin 3) (cs : Array (FE2 × FE2)) (M : Mem) : Prop :=
  cs.size = 4 ∧ ∀ j < 4, rdE2 M (challenge l j) = (cs[j]!).1.toE2 ∧
    rdE2 M (challenge l j + 2) = (cs[j]!).2.toE2

theorem program_sem (k : Fin 3) (cs : Array (FE2 × FE2)) (I : Array Word) (s : St)
    (hs : Inv s.M) (b : ByteArray) (hr : ∀ i < 32, rd s.M (150+i) = raw b i)
    (ch : Challenges k cs s.M) :
    let v := semXIR I (program k) s
    rdE2 v.M 16 = result (rd s.M 186) cs b ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let c := fun j => factor s.M (challenge k j)
  let z : E2 := Quad.C (pointK (rd s.M 186)).toBF64
  let rs := cs.toList.map roundOf
  have hc (j : Nat) (hj : j < 4) : c j = (rs.getD j default).α + (rs.getD j default).β * z := by
    have hcs : j < cs.size := hj.trans_eq ch.1.symm
    have e : rs.getD j default = roundOf cs[j]! := by
      simp [rs,List.getD_eq_getElem?_getD,hcs,getElem!_pos]
    rw [e]
    unfold c factor
    rw [(ch.2 _ hj).1,(ch.2 _ hj).2]
    rfl
  have inp : Input k (raw b) c s.M := ⟨hr,fun _ _ => rfl⟩
  obtain ⟨hv,hf⟩ := tree_sem k (raw b) c I 4 0 16 (by decide) (by decide)
    (by unfold rounds; decide) s hs inp
  refine ⟨hv.trans ?_,hf⟩
  rw [value_fold z 4 rs _ _ hc,result,row_eq,row_fold _ _ 4 (by simp [ch.1]) _ (by simp)]
  refine congrArg (fun g => Whir.foldRowE (m := 0) z 4 rs g lane0) ?_
  funext u
  rw [lane_raw _ _ _ (bitsToNat_lt u),getElem!_pos _ _ (by simpa using bitsToNat_lt u),Array.getElem_ofFn]
theorem check_sem (l : Fin 3) (rs : Array (FE2 × FE2)) (P : Polynomial E2) (I : Array Word)
    (s : St) (hs : Inv s.M) (b : ByteArray)
    (hr : ∀ i < 32, rd s.M (150+i) = raw b i) (hc : Challenges l rs s.M)
    (ht : Table l P s.M) :
    let v := semXIR I (checkRow l) s
    (rd v.M 208 ≠ 0 ↔ result (rd s.M 186) rs b = P.eval (algebraMap K E2 (rdK s.M 186))) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (program l) s
  let v := semXIR I (evaluate l) u
  obtain ⟨hh,hf⟩ := program_sem l rs I s hs b hr hc
  have hu : Inv u.M := inv_sem I (program_good l).1 hs
  have hx : rdK u.M 186 = rdK s.M 186 :=
    congrArg wK (frame I _ s (program_good l).1 hs 186 (by decide)
      ((program_good l).2.2.2 _ (by unfold Keep; omega)))
  have ht' : Table l P u.M := by
    refine ⟨ht.1,fun j hj => ?_⟩
    have ha : regs ≤ coeffBase+2*j := by unfold coeffBase regs; omega
    exact (rdE2_of_frame (hf _ ha) (hf _ (by omega))).trans (ht.2 j hj)
  obtain ⟨hv,he,hg⟩ := eval_sem l I u hu P ht'
  have keep (i : Nat) (hi : i < 32) (hj : 9 ≤ i) : rd v.M i = rd u.M i :=
    frame I _ u (eval_static l).1.1 hu i (by unfold regs; omega)
      ((eval_static l).2.2.2 i hj (.inl hi))
  have eq : rdE2 v.M 16 = rdE2 u.M 16 := rdE2_of_frame
    (keep _ (by decide) (by decide)) (keep _ (by decide) (by decide))
  change rdE2 u.M 16 = _ at hh
  change rdE2 v.M 32 = _ at he
  refine ⟨(compare_sem I v hv).trans ?_,fun i hi => ?_⟩
  · rw [eq,hh,he,hx]
  · exact (hframe I compareBoth v (by simp [compareBoth,Lo,Prim.dst,regs]) i hi).trans
      ((hg i hi).trans (hf i hi))
end Lvm6.Balanced.RowFold
