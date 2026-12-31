import Sponge76Message

namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Packed674.BEEP
open Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

-- Proof-only enumeration of the two physical limbs at each referenced
-- word. The executable verifier contracts the factors without building it.
noncomputable section

def many (n : Nat) (f : Nat → List Bridge.Term) := (List.range n).flatMap f
def times (s : FE2) (ts : List Bridge.Term) := ts.map (fun t => (t.1,s*t.2))
def emit (word : Nat) (a b : FE2) : List Bridge.Term := [(2*word,a),(2*word+1,b)]

theorem aggregate_append (f : Nat → FE2) (xs ys : List Bridge.Term) :
    aggregate f (xs ++ ys) = aggregate f xs + aggregate f ys := by
  induction xs with
  | nil => simp [aggregate]
  | cons x xs ih => rw [List.cons_append,aggregate_cons,aggregate_cons,ih,add_assoc]

theorem aggregate_many (f : Nat → FE2) (n : Nat) (g : Nat → List Bridge.Term) :
    aggregate f (many n g) = ∑ j ∈ range n, aggregate f (g j) := by
  induction n with
  | zero => simp [many,aggregate]
  | succ n ih =>
    rw [many,List.range_succ,List.flatMap_append,aggregate_append,sum_range_succ,← ih]
    simp [many]

theorem aggregate_times (f : Nat → FE2) (s : FE2) (ts : List Bridge.Term) :
    aggregate f (times s ts) = s * aggregate f ts := by
  induction ts with
  | nil => simp [aggregate,times]
  | cons x xs ih =>
    rw [times,List.map_cons,aggregate_cons,aggregate_cons,mul_add]
    unfold times at ih
    rw [ih,mul_assoc]

def mix (v : View) (a b : FE2) := v.d0 * a + v.d1 * b

theorem emit_eq (eq : Equation) (t n word : Nat) (a b : FE2)
    (len : eq.alphas.size = 12) (h : n < 2*live)
    (parity : n%2 = word%2) (hr : Bridge.route (word/2) = some (Bridge.slot (n/2))) :
    aggregate (Bridge.bank eq t).read (emit word a b) =
      mix (make eq t) a b * dst (make eq t) n := by
  have zero : aggregate (Bridge.bank eq t).read [] = 0 := rfl
  rw [emit,aggregate_cons,aggregate_cons,zero,add_zero]
  dsimp only
  rw [← Nat.add_zero (2*word),← limb_bank eq t n word 0 len h (by decide) parity hr,
      Nat.add_zero,← limb_bank eq t n word 1 len h (by decide) parity hr]
  simp only [limb,Nat.one_ne_zero,↓reduceIte,dst,mix]
  rw [low_periodic eq t n len]
  ring

def stateTerms (r : Row) (l : Nat) (a b : FE2) :=
  many 3712 fun i => times (src r i) (emit (2560*l + min i 2559) a b)

theorem state_terms_eq (eq : Equation) (t : Nat) (p : List FE2) (c : LaneRow)
    (l : Nat) (a b : FE2) (hl : l < 150) (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (stateTerms (row p c) l a b) =
      mix (make eq t) a b * (state (make eq t) (row p c)).read l := by
  rw [stateTerms,aggregate_many,state_eq _ _ _ _ _ hl,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : min i 2559 < 2560 := by omega
  rw [aggregate_times,emit_eq eq t _ _ _ _ len (by unfold live; omega) rfl (state_route l _ hl h)]
  ac_rfl

def parentTerms76 (r : Row) (w : Array (FE2 × FE2)) :=
  times (r.col.seg.getD 0 0 * src r 2487) (many 8 fun j =>
    let pair := w.getD j (0,0)
    emit (2560*(125+j%4)+(2485+j/4)) pair.1 pair.2)

theorem parent_eq (eq : Equation) (t : Nat) (r : Row) (w : Array (FE2 × FE2))
    (len : eq.alphas.size = 12) :
    aggregate (Bridge.bank eq t).read (parentTerms76 r w) =
      parent (make eq t) r w := by
  have hr : src r 2487 = r.page 9 * r.digit 183 := by
    rw [show (2487:Nat) = 183+256*9 by decide,src_tile _ _ _ (by decide),mul_comm]
  simp only [parentTerms76,aggregate_times,aggregate_many,parent,m2B_mul,sumRangeFE2_eq,hr]
  refine congrArg (fun x => r.col.seg.getD 0 0 * (r.page 9 * r.digit 183) * x) ?_
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have hs := state_route (125+j%4) (2485+j/4) (by omega) (by omega)
  rw [emit_eq eq t (2560*(125+j%4)+(2485+j/4)) _ _ _ len (by unfold live; omega) rfl hs,
    show 2560*(125+j%4)+(2485+j/4)=181+j/4+256*(1259+10*(j%4)) by omega,
    dst_tile _ _ _ (by omega),mix,mul_comm (make eq t).d0,mul_comm (make eq t).d1]

end
end Trial.Entry.Capture.Sponge
