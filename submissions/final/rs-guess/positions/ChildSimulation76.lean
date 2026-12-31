import ChildForest76
import UnifiedDecoderSound

import Child76Arithmetic
import UnifiedEntry

namespace Packed674.ChildForest76
open RecursionFast Lvm6 Lvm6.Inner4Ary Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem header_read (p : Proof) (sz : headerBytes ≤ p.size) (i : ℕ) (bound : i+32 ≤ headerBytes) :
    readDigestAt (p.extract 0 headerBytes) i = readDigestAt p i := by
  apply Vector.ext
  intro k hk
  have limit : i + k < min headerBytes p.data.size - 0 := by
    change headerBytes ≤ p.data.size at sz
    omega
  simp only [readDigestAt,Vector.getElem_ofFn,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
    Array.getElem?_extract,limit,↓reduceIte,Nat.zero_add]

/-- Every input used by the interactive verifier is a function of the
    first authenticated transcript message. This includes the public key. -/
theorem seed_valid {π : Proof} {h : Header} (read : parse π = some h)
    (valid : h.wire.size = 161872) :
    ValidSeedHdr4 (transcriptHeader h) 0 (nodeHeader h,treeHeader h) := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  cases Option.some.inj read
  change π.size = 161872 at valid
  have sz : headerBytes ≤ π.size := by rw [valid]; decide
  have bound : 7 < min headerBytes π.data.size - 0 := by
    change headerBytes ≤ π.data.size at sz
    have : headerBytes = 952 := rfl
    omega
  refine ⟨?_,?_,rfl,?_⟩
  · have eq : (π.extract 0 8).data.getD 7 0 = 50 := by rw [bad.2]; decide
    have b : 7 < min 8 π.data.size - 0 := by
      change headerBytes ≤ π.data.size at sz
      have : headerBytes = 952 := rfl
      omega
    simpa only [transcriptHeader,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
      Array.getElem?_extract,b,bound,↓reduceIte] using eq
  · simp only [transcriptHeader,ByteArray.size_extract,min_eq_left sz,Nat.sub_zero]
  · simp only [seedPair,transcriptHeader,nodeHeader,treeHeader,ByteArray.extract_extract,
      Nat.zero_add,min_eq_left (by decide : 920 ≤ headerBytes),
      header_read π sz 72 (by decide),header_read π sz 104 (by decide),
      header_read π sz 136 (by decide),header_read π sz 168 (by decide)]

end Packed674.ChildForest76

section ScopeUnifiedSimulation
namespace Packed674.ChildForest76
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
open Lvm6.Inner4Ary.Whir4Ext
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

open Lvm6.V (Val replay replayP tt keepPs addPs)
open Transcript (digestBytes_size win_digestBytes_append find_index_of_find?_some idx_lt_of_inWins4)

/-- Both reductions and the machine history come from the same verifier
    run in the actual oracle log, independently of any signing key. -/
theorem recovery_at [CheckedSpec] (guard : guardInner4All = true) {L : Log} (hb : ¬ FullBad4 L) (small : jointPotential L < 1)
    (vk : Digest) (π : Proof) : ExtractChild76.Goal vk π L := by
  classical
  intro h read same _key valid ns det run _off _caps _sources
  subst π
  obtain ⟨hSL,hSP,_,_⟩ := guardInner4All_ok guard
  have low : Transcript.sumT4 terminalFormat hSL hSP L < 1 := by
    unfold jointPotential Transcript.potential at small
    rw [ite_eq_right hb,dite_eq_left ⟨hSL,hSP⟩] at small
    exact small
  have seed := seed_valid read valid
  let x : Pair := (Unified.nodeHeader h, Unified.treeHeader h)
  obtain ⟨e0,e1,q0,q1,all⟩ := det
  obtain ⟨i,_,hi,eq0⟩ := find_index_of_find?_some q0
  obtain ⟨j,_,hj,eq1⟩ := find_index_of_find?_some q1
  simp only [decide_eq_true_eq] at eq0 eq1
  rcases e0 with ⟨_,a0⟩
  rcases e1 with ⟨_,a1⟩
  simp only at eq0 eq1
  subst eq0
  subst eq1
  have sz : (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size ≤ queryCap := by
    rw [ByteArray.size_append,digestBytes_size,seed.2.1]; decide
  have lo : 32 ≤ (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size := by
    rw [ByteArray.size_append,digestBytes_size]; omega
  have win := inWins4_fs_state lo sz
  rw [win_digestBytes_append] at win
  have root : IsNode4 L j (.prog 0 x ⟨argument 0 x, [], []⟩) :=
    Transcript.IsNode4.seed (idx_lt_of_inWins4 hb hi hj win) hi hj sz seed
  let start : NS4 := ⟨Unified.headerBytes,ByteArray.empty,a1,[],[],[]⟩
  have walk : (walk4 h.wire Trial.Replay.cfg.shape.levels ExtractChild76.schedule start
      (fun s => .ret (decide (s = ns)))).runLog L = some true := by
    unfold start
    rw [all]; simp [OProg.runLog]
  have aligned : openBufAlignedAux4 ExtractChild76.schedule true = true := by decide +kernel
  obtain ⟨nsFin,mid,eq,vals,buf,simulate⟩ :=
    Transcript.walk4_walkSim (fmt := terminalFormat) (b := 0) (x := x) hb h.wire Trial.Replay.cfg.shape.levels
      (fun l hl => by simp [Trial.Replay.cfg,Trial.Config.shape] at hl; rcases hl with rfl | rfl <;> decide)
      ExtractChild76.schedule true start _ aligned (fun _ => rfl) walk
  simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
  subst nsFin
  have replayed : replay (argument 0 x) (valsOfNV4 h.wire ns.acc) = true := by
    rw [argument,← runVF4_eq_replay (Trial.Entry.Child76.Refine.twin hSL hSP x.1 x.2)]
    exact run
  rw [vals,show valsOfNV4 h.wire start.acc = [] from rfl,List.nil_append,Lvm6.V.replay_eq] at replayed
  have trace : replayP (argument 0 x) mid = some (true,[]) := by
    cases hr : replayP (argument 0 x) mid with
    | none => rw [hr] at replayed; simp at replayed
    | some pr =>
      rw [hr] at replayed
      rcases pr with ⟨ok,rst⟩
      cases rst with
      | cons _ _ => simp at replayed
      | nil => simp at replayed; subst replayed; rfl
  have init : Transcript.WalkSim4W terminalFormat L h.wire 0 x start (ExtractChild76.schedule.flatMap rdWidths4Item) mid := ⟨{
    j := j, s := ⟨argument 0 x,[],[]⟩, h_cur := [], p_cur := argument 0 x,
    rds := [], capBytes := [], hNode := root, hj := ⟨_,hj⟩,
    hOpens := Relation.ReflTransGen.refl, hRds := rfl, hRdsLen := fun _ h => (by cases h),
    hWidths := rfl, hCapsLen := rfl, hCommits := rfl, hCapEq := fun _ h => (by simp [start] at h),
    hEvAcc := List.Forall₂.nil, hReplay := trace }⟩
  obtain ⟨last⟩ := simulate init
  have done := Transcript.rds_nil_of_buf_zero last buf
  have rep := last.hReplay
  rw [done] at rep
  simp only [List.map_nil,List.nil_append] at rep
  cases terminal : last.p_cur with
  | ret ok =>
    rw [terminal] at rep
    simp only [Lvm6.V.replayP,Option.some.injEq,Prod.mk.injEq] at rep
    obtain ⟨rfl,_⟩ := rep
    have result := Transcript.of_return terminalFormat hSL hSP hb low last.hNode
      (h := last.h_cur) ⟨terminal ▸ last.hOpens,fun _ _ _ a => by cases a⟩
    refine ⟨last.h_cur,⟨?_,last.hCommits,?_⟩,result⟩
    · have corr := last.hEvAcc
      rw [done] at corr
      simpa using corr
    · intro idx hi
      obtain ⟨co,ht,lv,lb,cb,cap,_,_,wire,_,_,word⟩ := last.hCapEq idx hi
      exact ⟨co,ht,lv,lb,cap,wire ▸ word⟩
  | fail | read _ | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
    rw [terminal] at rep; simp [Lvm6.V.replayP] at rep

end Packed674.ChildForest76
end ScopeUnifiedSimulation
