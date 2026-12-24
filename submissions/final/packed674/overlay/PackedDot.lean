import PackedFront

namespace Packed674.Front
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

private theorem sum_pair (a b : Nat → FE2) (r t : FE2) (n : Nat) :
    sumR (fun j => t * b j + r * a j) n = t * sumR b n + r * sumR a n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR, sumR, sumR, ih]; ring

theorem batch_lift (a b : FClaim) (r : FE2) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot7 (batchF r [liftTowerF b,a]).f lo hi s =
      (1 + betaFE2 + lo.headD 0) * dot7_20 b.f lo.tail hi s + r * dot7 a.f lo hi s := by
  cases lo with
  | nil => simp at hlo
  | cons x xs =>
    unfold dot7 dot7_20
    rw [← sum_pair]
    apply congrArg (fun f => sumR f 128)
    funext j
    simp [batchF, liftTowerF, dotF, powersF, powersFromF, List.zipWith]
    ring

theorem factored_eq (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts f g : List FE2) (r : FE2) (x : Hdr) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    factored sp o μ f g r lo hi s s.toArray =
      dot7 (claimOfBHF (frobBundleOfF (sp.sp1,sp.sp2) o μ ts) (tyFfastB x o)
        ((f,g),r)).f lo hi s := by
  have ht : lo.tail.length = 7 := by simp [hlo]
  unfold factored
  rw [frobDot7Fact_eq sp o μ ts f g lo hi s hlo hhi,
    regTotalDot7_20_eq o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s (sumF o.rv) ht hhi rfl]
  simp only [claimOfBHF,tyFfastB,claimsBFF,List.take_succ_cons,List.take_nil,
    List.drop_succ_cons,List.drop_nil,List.cons_append,List.nil_append]
  rw [batch_lift _ _ _ _ _ _ hlo]

end Packed674.Front
