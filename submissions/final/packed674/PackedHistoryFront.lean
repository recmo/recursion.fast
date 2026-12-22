import PackedHistoryDrive
import PackedExtChainHistory

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
open scoped Classical

variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

theorem Trail.answer (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i < p) :
    fmAns (target v) zeroDL L i = fmAns (target w) zeroDL R i := by
  obtain ⟨x,y,h,hx⟩ := a.data i hi
  obtain ⟨z,u,g,hz⟩ := b.data i (by rw [← b.len,a.len]; exact hi)
  rw [h,Option.some.injEq,Prod.mk.injEq] at g
  rw [hx,hz,g.2]

theorem Trail.state (a : Trail L v t p s) (b : Trail R w t q d)
    {i : Nat} (hi : i ≤ p) {x y : Digest} (h : At L v i x) (g : At R w i y) : x = y := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ h.pos)
  | succ i =>
    have eq := a.answer b (i := i) hi
    exact Option.some.inj (h.answer.symm.trans (eq.trans g.answer))

theorem Trail.front_eq (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 213 ≤ p) : front = other := by
  have pre := a.prefix b 213 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 7392 = w.extract 0 7392 at pre
  have sub (x y : Nat) (hx : x ≤ y) (hy : y ≤ 7392) : v.extract x y = w.extract x y := by
    have eq := congrArg (fun z : Proof => z.extract x y) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hy,Nat.min_eq_right hy] using eq
  have head := sub 0 840 (by decide) (by decide)
  rw [view.header,otherView.header] at head
  have body := sub (840+136) (7256+136) (by decide) (by decide)
  rw [view.body 840 7256 le_rfl (by decide) le_rfl,
    otherView.body 840 7256 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) head body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 840),Nat.max_eq_right (by decide : 840 ≤ 7256)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq

end Packed674.Machine.Chain
