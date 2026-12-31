import LinkDecoded76

namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000
noncomputable section
open Packed674.Columns14.Internal
namespace LinkFold
abbrev B := Columns14.Internal.Block
abbrev Terms := Array Bridge.Term
abbrev Frame := Terms × FE2 × FE2

def columns (l : Link) (b : B) (d : FE2) :=
  (List.range' b.offset [b.offset:b.offset+b.width].size).foldl (fun (s : FE2 × Array FE2) j =>
    let u := l.point.getD j 0
    let w := if j < 15 then some (l.weights.getD j 0)
             else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
    let c := (1+u)*w.getD 1
    let a := match w with | some t => t+u | none => (1:FE2)
    (s.1*c,s.2.map (· * c) ++ s.2.map (· * a))) (d,#[1])

def masks (b : B) := List.range' 1 [1:b.addr.size].size

def appendPairs (b : B) (cs : Array FE2) (scale : FE2) (ts : Terms) (ms : List Nat) :=
  ms.foldl (fun t m => emitPair t (moved76 b.addr[m]!) (scale*cs[m]!)) ts

def step (l : Link) (rho : FE2) (s : Frame) (b : B) : Frame :=
  let v := columns l b s.2.1
  (appendPairs b v.2 (s.2.2*rho) s.1 (masks b),v.1,s.2.2*rho)

def finish (rho : FE2) (s : Terms × FE2) (i : Nat) :=
  (emitWord s.1 (cell i 2487) (s.2*rho),s.2*rho)

def frame (l : Link) (rho : FE2) (bs : List B) := bs.foldl (step l rho) (#[],1,rho)

attribute [local irreducible] blocks
theorem normalize (l : Link) (rho : FE2) :
    linkTerms l rho =
      let s := frame l rho blocks.toList
      ((List.range' 0 [:4].size).foldl (finish rho)
        (emitPair s.1 (moved76 (accStart+88)) (rho*s.2.1),s.2.2)).1 := by
  simp only [linkTerms,← Array.forIn_toList,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure]
  rfl

variable (z : Idx → E2)

def payload (b : B) (cs : Array FE2) (m : Nat) :=
  cs[m]!.toE2 * pairAt (stack z) (moved76 b.addr[m]!)

theorem append_pairs (b : B) (cs : Array FE2) (scale : FE2) (ts : Terms) (ms : List Nat) :
    emitted z (appendPairs b cs scale ts ms) =
      emitted z ts + scale.toE2 * (ms.map (payload z b cs)).sum := by
  induction ms generalizing ts with
  | nil => simp [appendPairs]
  | cons m ms ih =>
    rw [show appendPairs b cs scale ts (m::ms) =
        appendPairs b cs scale (emitPair ts (moved76 b.addr[m]!) (scale*cs[m]!)) ms by rfl,
      ih,emit_pair,List.map_cons,List.sum_cons,FE2.fe2_mul_eq,mul_add,mul_assoc,add_assoc]
    rfl

end LinkFold
end
end Trial.Entry.Capture
