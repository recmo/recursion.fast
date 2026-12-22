import PackedBEEPTransfer

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def Ignores (n : Nat) (W : Weight) :=
  ∀ (v : Nat → E2) (w : (Fin 4 → Bool) → E2),
    W (fun i => w i • message (2^n+4) v) = W (fun i => w i • message (2^n) v)

theorem transmit_ignores (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (W : Weight)
    (b : Block) (r : FE2) (ss : List Check) : Ignores n (transmit n W b r ss) := by
  intro v w
  rw [transmit,transfer_eval,transfer_eval,recode_lane n hn hs,recode_exact n hn]

theorem low_truncate (k : Fin 3) (hk : k ≠ 2) (lo hi : Nat → E2) :
    message (2^bits k) (messageInput k lo hi) = message (2^bits k) lo := by
  unfold message
  refine sum_congr rfl fun i h => ?_
  have hi := mem_range.mp h
  simp [messageInput,lowCount,hk,dim,hi]

theorem projected_low (k : Fin 3) (hk : k ≠ 2) (b : Block) (W : Weight) (hw : Ignores (bits k) W)
    (lo hi : Nat → E2) :
    projected b W (polynomial k lo hi) = projected b W (message (2^bits k) lo) := by
  rw [polynomial_eq,show supplied k = 2^bits k+4 by simp [supplied,highCount,lowCount,hk,dim],
    projected_expand,projected_expand,hw,low_truncate k hk]

theorem lower_unbatch (k l : Fin 3) (hk : k ≠ 2) (dims : bits k = 4+bits l)
    (a : Block) (W : Weight) (hw : Ignores (bits k) W) (T : Tup E2 4)
    (r t : FE2) (tail : Array FE2) (terms : Array Term) (ss rows : Array Check)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (projected a W (polynomial k (interleaved l T) (highE tail)) - t.toE2)
      (polynomial k (interleaved l T) (highE tail)) (ss++rows).toList)
    (eq : transmit (bits l) W a r (ss++rows).toList T =
      (mix (bits k) r tail t terms (ss++rows).toList).1.toE2) :
    projected a W (polynomial k (interleaved l T) (highE tail)) = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => polynomial k (interleaved l T) (highE tail)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k (interleaved l T) (highE tail)).eval s.z.toE2 := by
  rw [transmit,transfer_message,← dims,← projected_low k hk a W hw _ (highE tail)] at eq
  exact unbatch k hk r t tail terms ss rows _ _ safe eq

end
end Packed674.BEEP
