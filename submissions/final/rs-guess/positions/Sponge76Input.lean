import Sponge76Carry
import Sponge76Terms

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

def prevTerms (r : Row) (l : Nat) (a b : FE2) :=
  (many 2037 fun i => times (src r (1+i)) (emit (2560*(125+l)+i) a b)) ++
  (many 31 fun i => times (src r (2438+i)) (emit (2560*(125+l)+2437+i) a b))

def msgTerms (r : Row) (l : Nat) (a b : FE2) :=
  many (if l < 14 then 2038 else 2037) fun i =>
    times (src r i) (emit (950272+17*i+l) a b)

def xTerms (r : Row) (l : Nat) (a b : FE2) :=
  many 449 fun i => times (src r (2038+i)) (emit (1015868+512*l+i) a b)

theorem prev_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 25) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (prevTerms (row p c) l a b) =
      mix (make eq t) a b * (previous (make eq t) (row p c)).read l := by
  rw [prevTerms,aggregate_append,aggregate_many,aggregate_many,
    previous_eq _ _ rfl rfl rfl _ hl,mul_add (mix (make eq t) a b),mul_sum,mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hr := state_route (125+l) i (by omega) (by omega)
    rw [aggregate_times,emit_eq eq t (2560*(125+l)+i) _ _ _ len (by unfold live; omega) rfl hr]
    ac_rfl
  · refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    have hr := state_route (125+l) (2437+i) (by omega) (by omega)
    rw [Nat.add_assoc (2560*(125+l)) 2437 i,aggregate_times,
      emit_eq eq t (2560*(125+l)+(2437+i)) _ _ _ len (by unfold live; omega) rfl hr]
    ac_rfl

theorem msg_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 17) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (msgTerms (row p c) l a b) =
      mix (make eq t) a b * (message (make eq t) (row p c)).read l := by
  rw [msgTerms,aggregate_many,
    message_eq _ _ (fun i => low_periodic eq t i len) rfl rfl rfl rfl _ hl,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : 17*i+l < 34643 := by
    have hh := mem_range.mp hi
    split at hh <;> omega
  rw [aggregate_times,
    emit_eq eq t (538602+17*i+l) _ _ _ len (by unfold live; omega) (by omega) (stream_route l i hl h)]
  ac_rfl

theorem x_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 17) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (xTerms (row p c) l a b) =
      mix (make eq t) a b * inputX (make eq t) (row p c) l := by
  rw [xTerms,aggregate_many,input_eq _ _ _ _ _ len,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [aggregate_times,
    emit_eq eq t (573842+450*l+i) _ _ _ len (by unfold live; omega) (by omega) (input_route l i hl h)]
  ac_rfl

end
end Trial.Entry.Capture.Sponge
