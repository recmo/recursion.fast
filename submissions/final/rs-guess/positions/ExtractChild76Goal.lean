import ExtractChild76Align
import Cantor
import SparsePack011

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

noncomputable def dec4 (U : Tup E2 (0 + 7)) : Stack := fun x =>
  (lowMsgF 15 (U fun i => x.testBit (15 + i)) fun i => x.testBit i).re

def Agrees (ev : List Ev) (w : WtE.Wt (0 + 7)) (σ : E2) (q : Stack) :=
  ∀ U : Tup E2 (0 + 7), DegLE (2^15 - 1 + 7) U →
    373500 - 7 ≤ (agree (domE 22 (by norm_num)) U
      (word4K Trial.Ladder.lane 0 (0+7) 22 (commits ev))).card →
    WtE.den w U = σ → q = dec4 U

def Goal (vk : Digest) (pi : Proof) (L : Log) : Prop :=
  ∀ h, Unified.parse pi = some h → h.wire = pi → h.vk = vk →
    h.wire.size = 161872 → ∀ ns : NS4, WalkEnd h L ns →
    runVF4 (ofVF (Trial.Replay.program76 (Unified.nodeHeader h) (Unified.treeHeader h))) h.wire ns.acc = true →
    ns.off = 161872 → ns.caps = [(952,22,6,776),(68904,20,6,1024)] →
    List.Forall₂ (XSpec.NV4MatchesSrc4 ExtractChild76.query h.wire L) ns.acc.reverse sources →
    ∃ ev, Unified.Machine.History pi L ns ev ∧
      ∃ q, Unified.jointOK (Unified.nodeHeader h) (Unified.treeHeader h) q ∧
      ∃ (w : WtE.Wt (0 + 7)) (σ : E2) (N : Nat), Trial.Ladder.initial.WOK w ∧
        OpenSem4 Trial.Ladder.initial Trial.Ladder.lastStd w σ (373500 - 7) (commits ev) (ev.drop N) ∧
        Agrees ev w σ q

end Packed674.ExtractChild76
