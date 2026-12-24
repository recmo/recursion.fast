import PackedExtWalk

-- Adapted from #901 CombinedCert by ext_transform.py.
namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
def lowBase : Nat := 2^33+2^22
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The even stages reuse the low buffer. The odd stages use a second
buffer beyond the largest conversion window of 2^18 base-field words. -/
def bankAt (v : Nat) := if v%2 = 0 then lowBase else lowBase+2^19

theorem bank_limits (h v : Nat) (hh : h ≤ 17) :
    regs ≤ bankAt v ∧ lowBase ≤ bankAt v ∧ bankAt v ≤ lowBase+2^19 ∧
    bankAt v+2*2^h ≤ XB.mem6B := by
  have ha : regs ≤ lowBase := by decide
  have hb : lowBase+2^19+2*2^17 ≤ XB.mem6B := by decide
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split <;> omega

theorem bank_disjoint (h v : Nat) (hh : h ≤ 17) :
    bankAt v+2*2^h ≤ bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ bankAt v := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  unfold bankAt; split_ifs <;> omega

theorem bank_windows (h v : Nat) (hh : h ≤ 17) :
    Windows (bankAt v) (bankAt (v+1)) (2*2^h) := by
  obtain ⟨hl,_,_,hu⟩ := bank_limits h v hh
  obtain ⟨hr,_,_,hb⟩ := bank_limits h (v+1) hh
  exact ⟨hl,hr,hu,hb,bank_disjoint h v hh⟩

theorem bank_target (l : Fin 3) (v : Nat) :
    RowFold.coeffBase + 2*RowFold.terms l ≤ bankAt v ∧
    bankAt v + 2*RowFold.terms l ≤ XB.mem6B := by
  obtain ⟨_,hl,_,hb⟩ := bank_limits 17 v le_rfl
  have ha : RowFold.coeffBase + 2*RowFold.terms l ≤ lowBase := by fin_cases l <;> decide
  have := (RowFold.terms_bound l).1
  exact ⟨ha.trans hl,by omega⟩

def layers (x : Nat → Nat → Nat → XIR) (h : Nat) : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (layers x h n) (x n (bankAt n) (bankAt (n+1)))

def LayerOk (x : Nat → Nat → Nat → XIR) (h : Nat) : Prop :=
  ∀ v < h, ∀ (I : Array Word) (s : St) (a : Nat → E2), Inv s.M → XB.mem6B ≤ s.M.size →
    Layer s.M (bankAt v) h v a →
    let t := semXIR I (x v (bankAt v) (bankAt (v+1))) s
    Inv t.M ∧ Layer t.M (bankAt (v+1)) h (v+1) a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) → rd t.M z = rd s.M z

theorem layers_static (x : Nat → Nat → Nat → XIR) (h n : Nat) {D C : Nat} (hn : n ≤ h)
    (hx : ∀ v < h, let p := x v (bankAt v) (bankAt (v+1))
      WF p ∧ NoLoopT p ∧ hasOut p = false ∧ sizeIR p ≤ D ∧ ∀ t, cost p t ≤ C) :
    WF (layers x h n) ∧ NoLoopT (layers x h n) ∧ hasOut (layers x h n) = false ∧
    sizeIR (layers x h n) ≤ 1+n*(D+1) ∧ ∀ t, cost (layers x h n) t ≤ 1+n*(C+1) := by
  induction n with
  | zero => simp [layers,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨hw,hl,ho,hz,hc⟩ := ih (by omega)
    obtain ⟨aw,al,ao,az,ac⟩ := hx n hn
    refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_⟩
    · simp [layers,hasOut,ho,ao]
    · rw [layers,sizeIR,Nat.succ_mul]; omega
    · intro t
      have := hc t
      have := ac t
      rw [layers,cost,Nat.succ_mul]; omega

theorem layers_sem (x : Nat → Nat → Nat → XIR) (h n : Nat) (hn : n ≤ h)
    (hx : LayerOk x h) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (a : Nat → E2) (read : ∀ i < 2^h, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (layers x h n) s
    Inv t.M ∧ Layer t.M (bankAt n) h n a ∧ rd t.M 209 = rd s.M 209 ∧
    ∀ z, regs ≤ z → (∀ v < n, z < bankAt (v+1) ∨ bankAt (v+1)+2*2^h ≤ z) →
      rd t.M z = rd s.M z := by
  induction n with
  | zero => exact ⟨hs,Layer.zero read,rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := semXIR I (layers x h n) s
    obtain ⟨hi,hl,ho,hf⟩ := ih (by omega)
    have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
    obtain ⟨ht,he,hr,hg⟩ := hx n hn I u a hi size hl
    exact ⟨ht,he,hr.trans ho,fun z hz' hout => (hg z hz' (hout n (by omega))).trans
      (hf z hz' (fun v hv => hout v (by omega)))⟩

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem block_ok (v : Nat) (hv : v < 17) : BlockOk v (passes v (v+1)) := by
  obtain ⟨hw,hl,ho,_,_,hf⟩ := passes_static v (v+1) hv
  refine ⟨hw,hl,ho,hf,?_⟩
  intro I s hs hz p q hp hq ls ld bs bd sep lo hi read upper empty
  have h := passes_sem v I s hs hz hp hq ⟨ls,ld,bs,bd,sep⟩ lo hi read upper empty _ le_rfl
  exact ⟨h.inv,h.state.finish,h.keep⟩

def forwardStage (h v src dst : Nat) : XIR :=
  .seq (Zero.clearTarget dst (2*2^h)) (stageWalk src dst h v (passes v (v+1)))

theorem passes_cost (h v t : Nat) (hh : h ≤ 17) (hv : v < h) :
    2^(h-(v+1)) * (cost (passes v (v+1)) t+9) ≤ 805*2^h := by
  have hv' : v < 17 := by omega
  have he := (passes_static v (v+1) hv').2.2.2.2.1 t
  have ha := Nat.mul_le_mul_right (19+35*(2*2^v)) (show v+1 ≤ 17 by omega)
  have hp : 0 < (2:Nat)^v := by positivity
  have hb : cost (passes v (v+1)) t+9 ≤ 805*2^(v+1) := by
    rw [pow_succ]; omega
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  rw [mul_left_comm,← pow_add,Nat.sub_add_cancel hv]

theorem forwardStage_static (h : Nat) (hh : h ≤ 17) (v : Nat) (hv : v < h) (src dst : Nat) :
    WF (forwardStage h v src dst) ∧ NoLoopT (forwardStage h v src dst) ∧
    hasOut (forwardStage h v src dst) = false ∧ sizeIR (forwardStage h v src dst) ≤ 1037 ∧
    ∀ t, cost (forwardStage h v src dst) t ≤ 29+823*2^h := by
  have hv' : v < 17 := by omega
  have hb : 2*2^h < 2^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  obtain ⟨a,b,c,d,e,_⟩ := Zero.clearTarget_static dst _ hb
  obtain ⟨f,g,j,k,m,_⟩ := stageWalk_static src dst h v _ (block_ok v hv') hh
  have hs := (passes_static v (v+1) hv').2.2.2.1
  refine ⟨⟨a,f⟩,⟨b,g⟩,by simp [forwardStage,hasOut,c,j],?_,?_⟩
  · rw [forwardStage,sizeIR,d,k,hs]; omega
  · intro t
    have := passes_cost h v t hh hv
    rw [forwardStage,cost,e,m]; omega

end Lvm6.Balanced.Basis

namespace Lvm6.Balanced.Basis
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


theorem forwardStage_ok (h : Nat) (hh : h ≤ 17) : LayerOk (forwardStage h) h := by
  intro v hv I s a hs hz read
  obtain ⟨ls,ld,bs,bd,sep⟩ := bank_windows h v hh
  let src := bankAt v
  let dst := bankAt (v+1)
  let u := semXIR I (Zero.clearTarget dst (2*2^h)) s
  have clear := Zero.clearTarget_words dst _ ld bd I s hs hz
  have size : XB.mem6B ≤ u.M.size := clear.size.symm ▸ hz
  have hu : Layer u.M src h v a := by
    intro b hb i hi
    have bound : b*2^v+i < 2^h := by
      have hh' := Nat.mul_le_mul_right (2^v) hb
      rw [Nat.succ_mul b,← pow_add,Nat.sub_add_cancel hv.le] at hh'
      omega
    rw [← read b hb i hi]
    have rg : 35 < regs := by decide
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    unfold src dst at *
    rw [clear.keep _ (by omega) (by omega),clear.keep _ (by omega) (by omega)]
  obtain ⟨ht,out,keep⟩ := stageWalk_sem src dst h v _ (block_ok v (by omega)) hh hv
    I u clear.inv size ls ld bs bd sep a hu clear.written
  have rg : 209 < regs := by decide
  refine ⟨ht,out,?_,?_⟩
  · exact (keep 209 (by decide) (.inl (by unfold dst; omega))).trans
      (clear.keep 209 (by decide) (.inl (by omega)))
  · intro z hr ho
    exact (keep z (by omega) ho).trans (clear.keep z (by omega) ho)

def convertTarget (h : Nat) : XIR := layers (forwardStage h) h h

theorem convertTarget_static (h : Nat) (hh : h ≤ 17) :
    WF (convertTarget h) ∧ NoLoopT (convertTarget h) ∧ hasOut (convertTarget h) = false ∧
    sizeIR (convertTarget h) ≤ 1+h*1038 ∧
    ∀ t, cost (convertTarget h) t ≤ 1+h*(29+823*2^h+1) :=
  layers_static (forwardStage h) h h (D := 1037) (C := 29+823*2^h) le_rfl
    (fun v hv => forwardStage_static h hh v hv _ _)

end Lvm6.Balanced.Basis
