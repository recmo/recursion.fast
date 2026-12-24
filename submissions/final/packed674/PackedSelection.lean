import PackedCollect
import PackedCompletion
import PackedCoefficients
import LvmXAgree

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning Finset
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

theorem collect_static (l : Fin 3) {test : XIR} (safe : SafeProbe test) :
    WF (collect l test) ∧ NoLoopT (collect l test) ∧ hasOut (collect l test) = false ∧
    sizeIR (collect l test) = sizeIR test + 90 ∧
    ∀ t, cost (collect l test) t = 21 + domainSize l * (cost test t + 52 + 10*quota l) := by
  obtain ⟨⟨hw,hn,ho,hc,_⟩,hs,ht⟩ := accept_safe l safe
  simp [collect,scanRows,resetRows,step,beginScan,advance,WF,NoLoopT,hasOut,Writes,Prim.dst,
    hw,hn,ho,hc,sizeIR,cost,blkSteps,hs,ht,cursor,cTmp,regs,toNat_toWord (count_lt l)]
  constructor
  · omega
  · intro t; ring

-- The scanner uses the logical cursor. Actual field coordinates may
-- repeat. Its stored prefix contains no duplicates.
theorem selected {l : Fin 3} (x : Position l → Word) (ok : Position l → Bool)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Position l)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota l + 15 + loss ≤ A.card) :
    let t := semXIR I (collect l test) s
    Inv t.M ∧ Outside s.M t.M ∧ rd t.M countAddr = toWord (quota l) ∧
    ∃ (pos : Fin (quota l) → Position l) (dom : Fin (quota l) ↪ K),
      ∀ j, ok (pos j) = true ∧ rd t.M (positions+j.val) = toWord (pos j).val ∧
        rd t.M (coords+j.val) = x (pos j) ∧ dom j = rdK t.M (coords+j.val) := by
  let xs := List.finRange (domainSize l)
  let ys := Select.pick x ok xs (quota l)
  obtain ⟨hv,ho,hs'⟩ := collect_run x ok I s hs hz safe good
  obtain ⟨hd,hq,ha⟩ := Select.pick_spec x ok xs (quota l)
    (Select.enough_visible x ok xs (quota l) loss hr A miss enough)
  have len : ys.length = quota l := hq
  let ix := fun j : Fin (quota l) => (⟨j.val,by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (quota l) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  refine ⟨hv,ho,hs'.1.trans (congrArg toWord hq),pos,dom,?_⟩
  intro j
  obtain ⟨hx,hp⟩ := hs'.2 j.val (ix j).isLt
  refine ⟨(ha _ (List.get_mem ys (ix j))).2,hp,hx,?_⟩
  exact congrArg wK hx.symm

end Lvm6.Balanced.Rows
