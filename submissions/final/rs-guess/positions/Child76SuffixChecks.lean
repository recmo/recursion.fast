import Child76Suffix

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

open Lvm6.Leaf.Dep
def HighValues (M : Mem) (hi : List C2) (ps : Fin 31 → Fin (2^22)) : Prop :=
  ∀ i : Fin 31, ev2 M (ld2 (pbC+200+2*i.val)) =
    (Lvm6.Whir.highF 15 7 (hi.map (ev2 M))).eval (Lvm6.Whir.domE 22 (by decide) (ps i))

def ValuesCheck : Prop :=
  ∀ (c : Ctx) (M : Mem) (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)),
    RndsRep M rc rs → ∀ (pa : Array Nat) (ps : Fin 31 → Fin (2^22)),
    pa.toList = (List.ofFn fun k => (ps k : ℕ)) → ∀ (hi : List C2)
    (rows : List (List (Option Nat))) (g : Cell), g.val M = 1 → HighValues M hi ps →
    HsA c M (Trial.publicVals pa rc hi [] rows g) (fun r => r.1.map (ev2 M) =
      List.ofFn (vals4KStd Ladder.lane 22 7 15 (by decide) rs (hi.map (ev2 M)) ps (rowsOf M rows)))

def finalFold (pb : Array Nat) (rc : List RndC) (rows : List (List (Option Nat))) (g : Cell) := do
  let zz ← g2Zero ⟨g,g⟩
  mapB (fun i => Trial.fold (some (kOf pb[i]!)) zz zz 6 rc
    (lanesC false zz.re 6 (rows.getD i []))) (List.range pb.size)

def FinalCheck : Prop :=
  ∀ (c : Ctx) (M : Mem) (rc : List RndC) (rs : List (Lvm6.Whir.Rnd E2)),
    RndsRep M rc rs → ∀ (pb : Array Nat) (ps : Fin 20 → Fin (2^20)),
    pb.toList = (List.ofFn fun k => (ps k : ℕ)) →
    ∀ (rows : List (List (Option Nat))) (g : Cell), g.val M = 1 →
    HsA c M (finalFold pb rc rows g) (fun r => r.map (ev2 M) =
      List.ofFn (fv4KStd lane4E2 20 6 (by decide) rs ps (rowsOf M rows)))

end Trial.Entry.Child76.Refine
