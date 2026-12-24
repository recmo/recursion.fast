import PackedExtTransfer

namespace Packed674.Machine.Transfer
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000

variable (f : Nat → Layout)
def many : Nat → XIR
  | 0 => .blk []
  | k+1 => .seq (many k) (copy (f k))

structure Valid (n width : Nat) : Prop where
  fits : ∀ i < n, Fits (f i)
  columns : ∀ i < n, (f i).count = width
  separate : ∀ i < n, ∀ j < width, ∀ k < n, ∀ l < width,
    address (f i) j < origin (f k) l
  injective : ∀ i < n, ∀ j < width, ∀ k < n, ∀ l < width,
    address (f i) j = address (f k) l → i = k

variable {f} {n width : Nat}

theorem many_static (h : Valid f n width) (hw : width < 2^64) (t : Nat) (k : Nat) (hk : k ≤ n) :
    WF (many f k) ∧ NoLoopT (many f k) ∧ hasOut (many f k) = false ∧
      sizeIR (many f k) ≤ 2+49*k ∧ cost (many f k) t ≤ 2+(33+32*width)*k := by
  induction k with
  | zero => simp [many,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ k ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (by omega)
    have count := h.columns k hk
    obtain ⟨u,v,w,x,y,_⟩ := static (f k) t (by omega)
    rw [count] at y
    refine ⟨⟨a,u⟩,⟨b,v⟩,?_,?_,?_⟩
    · simp [many,hasOut,c,w]
    · rw [many,sizeIR]; omega
    · rw [many,cost,Nat.mul_succ]; omega

theorem many_sem (h : Valid f n width) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (k : Nat) (hk : k ≤ n) :
    let t := semXIR I (many f k) s
    X.Inv t.M ∧ (∀ i < k, ∀ j < width, rd t.M (address (f i) j) = value (f i) s.M j) ∧
    ∀ z, regs ≤ z → (∀ i < k, ∀ j < width, z ≠ address (f i) j) → rd t.M z = rd s.M z := by
  induction k with
  | zero =>
    exact ⟨hs,fun _ e => False.elim (by omega),fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨hi,out,keep⟩ := ih (by omega)
    let a := semXIR I (many f k) s
    have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
    obtain ⟨ht,read,fr⟩ := copy_sem _ (h.fits k hk) I a hi size
    have count := h.columns k hk
    rw [many,semXIR_seq]
    refine ⟨ht,?_,?_⟩
    · intro i e j hj
      by_cases last : i = k
      · subst i
        refine (read j (by omega)).trans ?_
        have low := (h.fits k hk).low
        have high := h.separate k hk j hj k hk j hj
        have le : (f k).dst ≤ address (f k) j := Nat.le_add_right _ _
        have eq := keep (origin (f k) j) (by omega) (fun u hu v hv =>
          (h.separate u (by omega) v hv k hk j hj).ne')
        simp only [value,a,eq]
      · have low := (h.fits i (by omega)).low
        have le : (f i).dst ≤ address (f i) j := Nat.le_add_right _ _
        exact (fr _ (low.trans le) (fun u hu he =>
          last (h.injective i (by omega) j hj k hk u (by omega) he))).trans (out i (by omega) j hj)
    · intro z hz' ho
      exact (fr _ hz' (fun j hj => ho k (by omega) j (by omega))).trans
        (keep _ hz' (fun i e => ho i (by omega)))

end Packed674.Machine.Transfer
