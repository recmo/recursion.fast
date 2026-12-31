import ExtractChild76Goal

namespace Packed674.ExtractChild76
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
set_option autoImplicit false
set_option maxRecDepth 18000


def Ready (x y : Hdr4) (h : List Ev) : Prop :=
  ∃ q, Unified.jointOK x y q ∧
  ∃ (w : WtE.Wt (0 + 7)) (σ : E2) (N : Nat), Trial.Ladder.initial.WOK w ∧
    OpenSem4 Trial.Ladder.initial Trial.Ladder.lastStd w σ (373500 - 7) (commits h) (h.drop N) ∧
    Agrees h w σ q

end Packed674.ExtractChild76
