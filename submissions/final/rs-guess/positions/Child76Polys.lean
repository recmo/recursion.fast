import Child76SuffixChecks

-- Specialization of the generic terminal phases in SparsePack014.
namespace Trial.Entry.Child76.Refine
open Packed674 Packed674.Unified Packed674.Unified.Terminal
open Trial.Replay (plan)
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost (geo itree isp ity iring iopen)

def FinalValues (M : Mem) (pb : Array Nat) (sc : List C2) (ps : Fin 20 → Fin (2^20)) : Prop :=
  ((List.range pb.size).map fun i => ld2 (pbC+400+2*i)).map (ev2 M) =
    List.ofFn fun k : Fin 20 => (Ladder.lastStd.Fv.fpoly (sc.map (ev2 M)) Whir.lane0).eval
      (Ladder.lastStd.Fv.dom (ps k))

structure Evaluations (M : Mem) (pa pb : Array Nat) (a0Hi a1Sc : Nat) : Prop where
  high : ∀ ps : Fin 31 → Fin (2^22), pa.toList = (List.ofFn fun k => (ps k : ℕ)) →
    HighValues M ((List.range 7).map fun j => ld2 (a0Hi+2*j)) ps
  final : ∀ ps : Fin 20 → Fin (2^20), pb.toList = (List.ofFn fun k => (ps k : ℕ)) →
    FinalValues M pb ((List.range 518).map fun j => ld2 (a1Sc+2*j)) ps

def Patched (M : Mem) (a b : Array Nat) : Prop :=
  Evaluations M (positions Auth.first a) (positions Auth.second b) (address 21) (address 47)

end Trial.Entry.Child76.Refine
