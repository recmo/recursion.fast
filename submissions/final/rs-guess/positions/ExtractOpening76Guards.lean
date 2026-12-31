import ExtractOpening76Tail
import Record76

namespace Trial.Entry.Public.Record76
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters Polynomial Machine
open Packed674.Opening76Domain
open Lvm6.Balanced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

theorem high_nonzero {h : ByteArray} (ok : highBlock h 0 = true) :
    ∃ j < 4, highE (highFour h) j ≠ 0 := by
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp ok
  have lt := List.mem_range.mp hj
  refine ⟨j,lt,?_⟩
  rw [highFour,highE,getElem!_pos _ _ (by rw [Array.size_ofFn]; exact lt),Array.getElem_ofFn]
  have nz := of_decide_eq_true nz
  rw [Nat.zero_add] at nz
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))

theorem terminal_degree {h : ByteArray} (ok : highBlock h 1552 = true) :
    4 < (terminalPoly (tailPoly h)).natDegree ∧
    (terminalPoly (tailPoly h)).natDegree ≤ Route.degree .last := by
  rw [tailPoly,Columns14.terminal_eq]
  refine ⟨?_,Nat.le_sub_one_of_lt (Basis.message_lt (by decide) (by decide) _)⟩
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp ok
  have lt := List.mem_range.mp hj
  refine lt_of_lt_of_le (show 4 < 97+j by omega)
    (message_lower _ _ _ (by decide) (by omega) ?_)
  rw [highE,getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  rw [show 16*(97+j) = 1552+16*j by omega]
  exact fun eq => of_decide_eq_true nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))

variable {L : Log} {d : Record76 L} {t : Checked} {vk stmt : Digest} {pi : Proof}

def visibility (ok : d.Valid t vk stmt pi) (g : Guarded d) : ∀ l, Visibility L l
  | .first => {
      pre := L.take (d.i.val+1)
      root := d.s.cap
      pairs := d.a
      poly := fun u => earlyPoly (points (Table.complete L u)) .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high
      count := by rw [← ok.blocks.first.2.2.1]; rfl
      degree := by
        intro u
        let T := Route.message (points (Table.complete L u)) .middle (L.take (d.j.val+1)) d.u.j.next.1 d.u.j.next.2
        have h := Columns14.guarded (n := 97*2^8) (by decide) (by decide)
          (Machine.interleaved 1 T) _ (high_nonzero g.first)
        exact ⟨h.1,h.2.trans (by decide)⟩
      stable := by
        intro u v eq
        unfold earlyPoly Route.message
        dsimp only
        rw [show nextLayer .first = .middle from rfl,eq .middle (by decide)] }
  | .middle => {
      pre := L.take (d.j.val+1)
      root := d.u.j.next.1
      pairs := d.b
      poly := fun u => earlyPoly (points (Table.complete L u)) .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high
      count := by rw [← ok.blocks.mid.2.2.1]; rfl
      degree := by
        intro u
        let T := Route.message (points (Table.complete L u)) .last (L.take (d.k.val+1)) d.u.k.next.1 d.u.k.next.2
        exact Columns14.guarded (n := 97*2^4) (by decide) (by decide)
          (Machine.interleaved 2 T) _ (high_nonzero g.mid)
      stable := by
        intro u v eq
        unfold earlyPoly Route.message
        dsimp only
        rw [show nextLayer .middle = .last from rfl,eq .last (by decide)] }
  | .last => {
      pre := L.take (d.k.val+1)
      root := d.u.k.next.1
      pairs := d.v.cs
      poly := fun _ => terminalPoly (tailPoly d.v.high)
      count := by rw [← ok.blocks.last.2.2.1]; rfl
      degree := fun _ => terminal_degree g.last
      stable := fun _ _ _ => rfl }

end
end Trial.Entry.Public.Record76
