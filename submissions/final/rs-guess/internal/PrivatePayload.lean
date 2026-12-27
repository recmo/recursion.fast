import PrivateTrail
import PrivateKey

-- Adapted from SharedFrontData. The unqueried header suffix comes from the fixed key.

namespace Packed674.Columns14.Internal
open Packed674.Machine Lvm.FS Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
variable {L : Log} (π : ByteArray)
open scoped Classical
theorem drive_replay {R : Log} {q : ByteArray} (hist : History L q R) (clean : ¬FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool, (driveN π [] schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v,hv,hr⟩ := walk_replays π schedule simple_schedule s k (drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen
end Packed674.Columns14.Internal

/-! ## FrontData -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm6.V Lvm6.Subfield32.Fast
open Machine.Chain (connected)
set_option maxRecDepth 20000
variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

-- Only the payload after the 64-byte masked suffix is contiguous.
theorem payload_connected :
    (List.range 150).all (fun i =>
      (span (i+2)).1 + (span (i+2)).2 == (span (i+3)).1) := by decide +kernel

theorem Trail.payload (a : Trail L v t p s) (b : Trail R w t q d)
    (hi : 152 ≤ p) : v.extract 120 4688 = w.extract 120 4688 := by
  have aux (i : Nat) (bound : i ≤ 150) :
      120 ≤ (span (i+2)).1 ∧ v.extract 120 (span (i+2)).1 = w.extract 120 (span (i+2)).1 := by
    induction i with
    | zero =>
      rw [show span (0+2) = (120,40) by unfold span; rfl]
      simp
    | succ i ih =>
      obtain ⟨le,prev⟩ := ih (by omega)
      have next := eq_of_beq (List.all_eq_true.mp payload_connected i (List.mem_range.mpr (show i < 150 by omega)))
      have data := a.pieces b (i := i+2) (by omega) (by omega)
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left le,
        Nat.max_eq_right (Nat.le_add_right ..),next] at eq
      exact ⟨le.trans ((Nat.le_add_right ..).trans next.le),eq⟩
  have pre := (aux 150 le_rfl).2
  rw [show 150+2 = 152 by rfl,schedule_fit.mix] at pre
  exact pre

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

theorem Trail.front_eq {vk c c' : Digest} (a : Trail L v t p s) (b : Trail R w t q d)
    (view : View π front v) (otherView : View ρ other w) (hi : 152 ≤ p)
    (key : Internal.matchesHeader vk c front = true)
    (key' : Internal.matchesHeader vk c' other = true) : front = other ∧ c = c' := by
  have pre := a.payload b hi
  have head := a.pieces b (i := 1) (by decide) (by omega)
  change v.extract 0 56 = w.extract 0 56 at head
  rw [view.header,otherView.header] at head
  have hdr := (Internal.restore_header view.hf key).trans
    ((congrArg (Internal.restoredHeader vk) head).trans (Internal.restore_header otherView.hf key').symm)
  simp only [Internal.matchesHeader,Bool.and_eq_true,beq_iff_eq] at key key'
  refine ⟨?_,key.1.1.symm.trans ((congrArg (fun z : Proof => Lvm.digestAt z 24) hdr).trans key'.1.1)⟩
  have body := congrArg (fun z : Proof => z.extract (120+136-120) (4552+136-120)) pre
  rw [ByteArray.extract_extract,ByteArray.extract_extract] at body
  change v.extract (120+136) (4552+136) = w.extract (120+136) (4552+136) at body
  rw [view.body 120 4552 le_rfl (by decide) le_rfl,
    otherView.body 120 4552 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) hdr body
  rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 120),Nat.max_eq_right (by decide : 120 ≤ 4552)] at eq
  rw [← view.hf,ByteArray.extract_zero_size,show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq
theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩

end
end Packed674.Columns14.SharedChain
end
