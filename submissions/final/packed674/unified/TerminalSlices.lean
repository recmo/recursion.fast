import TerminalEvents
import TerminalReduce

namespace Packed674.Unified.Terminal
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node
open Emit (plan openings)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open private Lvm6.Inner4Ary.Node.afterV_commit from Lvm6Inner4Node

structure Plain (M : Mem) (ls : List Lvm6.Item) (a : Nat) (vs : List V.Val) : Prop where
  events : EvMatch M (layItems ls a) (vs.map toEv)
  scalar : NoRows vs
  pow : PowLay M (layItems ls a)

/-- Consume a contiguous arithmetic slice while keeping the open index fixed. -/
theorem consume {M : Mem} {P : List PE6} {os : List Open4Q} {L : List Lev4} {ws : List Word}
    {w : WS4Sim} {j : Nat} {R : List Item4} {vs : List V.Val}
    (items : List Item4) (plain : items.all isPlain4 = true)
    (ev : Events M P os L ws w j (items ++ R) vs) :
    ∃ a b, vs = a ++ b ∧ Plain M (items.filterMap toItem6) (laneW4 P w) a ∧
      Events M P os L ws (walkPlan4Sim L w items).2 j R b := by
  induction items generalizing w vs with
  | nil =>
    exact ⟨[], vs, rfl, ⟨List.Forall₂.nil, by simp [NoRows], by simp [PowLay,layItems]⟩, ev⟩
  | cons it items ih =>
    rw [List.all_cons,Bool.and_eq_true] at plain
    obtain ⟨hp,hr⟩ := plain
    rw [List.cons_append,Events] at ev
    obtain ⟨s,t,rfl,head,tail⟩ := ev
    have idx : (stepMeta4 0 j none it).2.1 = j := by cases it <;> simp [isPlain4,stepMeta4] at hp ⊢
    rw [idx] at tail
    obtain ⟨a,b,rfl,hp2,ev2⟩ := ih hr tail
    obtain ⟨x,hx⟩ := toItem6_of_plain hp
    have h1 : EvMatch M (layItems [x] (laneW4 P w)) (s.map toEv) ∧ NoRows s ∧
        PowLay M (layItems [x] (laneW4 P w)) ∧ layEnd [x] (laneW4 P w) = laneW4 P (stepPlan4 L w it).2 := by
      cases it <;> simp only [isPlain4,toItem6,Option.some.injEq,Bool.false_eq_true] at hp hx
      all_goals subst hx; exact head
    have hls : (it::items).filterMap toItem6 = [x] ++ items.filterMap toItem6 := by
      simp [hx]
    refine ⟨s ++ a,b,(List.append_assoc _ _ _).symm,?_,?_⟩
    · rw [hls]
      constructor
      · rw [layItems_append,h1.2.2.2,List.map_append]
        exact List.rel_append h1.1 hp2.events
      · intro v hv
        exact (List.mem_append.mp hv).elim (h1.2.1 v) (hp2.scalar v)
      · rw [layItems_append,h1.2.2.2]
        intro a g hm
        exact (List.mem_append.mp hm).elim (h1.2.2.1 a g) (hp2.pow a g)
    · rw [walkPlan4Sim]; exact ev2

theorem commit_after {M : Mem} (wd a : ℕ) {vc1 : List V.Val}
    (hp : PowLay M (layItems [.D 44, .E 2] a)) (hn : NoRows vc1)
    (he : EvMatch M (layItems [.D 44, .E 2] a) (vc1.map toEv)) :
    afterV (Unified.commit4 wd) (.cap 22 wd :: vc1) =
      some (.ret [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
                  (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]) := by
  have hlay : layItems [.D 44, .E 2] a =
      layItems [.D 44] a ++ (layItems [.E 1] (a + 9 * 44) ++ (layItems [.E 1] (a + 9 * 44 + 2) ++ [])) := by
    simp only [layItems, List.append_nil, List.range_succ, List.range_zero,
      List.nil_append, List.map_singleton, List.cons_append]
    rfl
  have hR : Runs M (layItems [.D 44, .E 2] a)
      (draws4E2 43 >>= fun zv => e2Read >>= fun y1 => e2Read >>= fun y2 =>
        pure [(fun pt => eqPt (zv.take 22) pt, y1), (fun pt => eqPt (zv.drop 22) pt, y2)])
      (· = [(fun pt => eqPt ((draws M a 44).take 22) pt, ev2 M (ld2 (a + 9 * 44))),
            (fun pt => eqPt ((draws M a 44).drop 22) pt, ev2 M (ld2 (a + 9 * 44 + 2)))]) := by
    rw [hlay]
    refine runs_bind (runs_draws4E2 M 43 a) fun zv hzv =>
      runs_bind (runs_e2Read' M (a + 9 * 44)) fun y1 hy1 =>
        runs_bind (runs_e2Read' M (a + 9 * 44 + 2)) fun y2 hy2 =>
          runs_pure (by rw [hzv, hy1, hy2])
  obtain ⟨out, hout, hEq⟩ := afterV_of_runs hR hp hn he
  subst hEq
  have hcap : afterV (VerifierProgram.readCommitment 22 wd) [.cap 22 wd] = some (.ret ()) :=
    Lvm6.Inner4Ary.Node.afterV_commit 22 wd
  unfold Unified.commit4
  rw [show V.Val.cap 22 wd :: vc1 = [.cap 22 wd] ++ vc1 from rfl, afterV_bind_append _ hcap vc1]
  exact hout

def spongeSlice : List Item4 :=
  rep4 12 [.G 1] ++ [.E 25] ++ [.G 4, .D 6, .E 1] ++
  rep4 8 (rep4 14 (rnd4 2 2) ++ rep4 11 (rnd4 3 2) ++ [.E 3, .G 2]) ++
  rep4 7 (rnd4 2 2) ++ [.E 1] ++ rep4 7 (rnd4 2 2) ++ [.E 64]

def linkSlice : List Item4 :=
  rep4 17 [.G 1] ++ rep4 12 (rnd4 2 2) ++ [.E 6]

open Cost (geo itree isp ity iring iopen)
def capCursor := (stepPlan4 shape.levels ⟨2,1,0,[],0⟩ (.cap4 0)).2
def treeCursor := (walkPlan4Sim shape.levels capCursor [.D 44,.E 2]).2
def spongeCursor := (walkPlan4Sim shape.levels treeCursor shape.treePart).2
def linkCursor := (walkPlan4Sim shape.levels spongeCursor spongeSlice).2
def typedCursor := (walkPlan4Sim shape.levels linkCursor linkSlice).2
def ringCursor := (walkPlan4Sim shape.levels typedCursor typedPart2).2
def openCursor := (walkPlan4Sim shape.levels ringCursor (shape.ringPart true)).2

set_option maxHeartbeats 2600000 in
theorem aligned :
    (shape.levels.getD 0 default).ht = 22 ∧ (shape.levels.getD 0 default).leafB / 8 = 194 ∧
    spongePartD8 12 = spongeSlice ++ linkSlice ∧
    shape.treePart.all isPlain4 = true ∧ shape.treePart.filterMap toItem6 = Lvm6.QK.treeItems 18 ∧
    spongeSlice.all isPlain4 = true ∧ spongeSlice.filterMap toItem6 = spItemsD8 12 ∧
    linkSlice.all isPlain4 = true ∧ linkSlice.filterMap toItem6 = linkItems ∧
    typedPart2.all isPlain4 = true ∧ typedPart2.filterMap toItem6 = typedItems ∧
    (shape.ringPart true).all isPlain4 = true ∧
    (shape.ringPart true).filterMap toItem6 = [.B,.G 17,.D 32] ∧
    laneW4 plan capCursor = geo.laneAt 1 ∧ laneW4 plan treeCursor = geo.laneAt itree ∧
    laneW4 plan spongeCursor = geo.laneAt isp ∧
    laneW4 plan linkCursor = layEnd (spItemsD8 12) (geo.laneAt isp) ∧
    laneW4 plan typedCursor = geo.laneAt ity ∧ laneW4 plan ringCursor = geo.laneAt iring ∧
    laneW4 plan openCursor = geo.laneAt iopen := by
  decide +kernel

structure Segments (M : Mem) (vs : List V.Val) where
  commit : List V.Val
  tree : List V.Val
  sponge : List V.Val
  link : List V.Val
  typed : List V.Val
  ring : List V.Val
  opening : List V.Val
  eq : vs = (.cap 22 194 :: commit) ++ (tree ++ ((sponge ++ link) ++ (typed ++ (ring ++ opening))))
  cap : Plain M [.D 44,.E 2] (geo.laneAt 1) commit
  treeMatch : Plain M (Lvm6.QK.treeItems 18) (geo.laneAt itree) tree
  spMatch : Plain M (spItemsD8 12) (geo.laneAt isp) sponge
  lkMatch : Plain M linkItems (layEnd (spItemsD8 12) (geo.laneAt isp)) link
  tyMatch : Plain M typedItems (geo.laneAt ity) typed
  ringMatch : Plain M [.B,.G 17,.D 32] (geo.laneAt iring) ring
  opens : Events M plan openings shape.levels (wsOf M) openCursor 0 shape.openPart2 opening

private theorem schedule_split :
    schedule = .cap4 0 :: ([.D 44,.E 2] ++ (shape.treePart ++ (spongeSlice ++
        (linkSlice ++ (typedPart2 ++ (shape.ringPart true ++ shape.openPart2)))))) := by
  rw [schedule,aligned.2.2.1,show shape.commitPart2 = [.cap4 0,.D 44,.E 2] from rfl]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

attribute [local irreducible] shape schedule plan openings geo spongeSlice linkSlice typedPart2

theorem segments {M : Mem} {vs : List V.Val}
    (ev : Events M plan openings shape.levels (wsOf M) ⟨2,1,0,[],0⟩ 0 schedule vs) :
    Nonempty (Segments M vs) := by
  obtain ⟨ht,hw,_,pt,ft,ps,fs,pl,fl,py,fy,pr,fr,lc,lt,ls,ll,ly,lr,_⟩ := aligned
  rw [schedule_split,Events] at ev
  obtain ⟨cap,rest,rfl,hcap,e⟩ := ev
  change cap = [.cap (shape.levels.getD 0 default).ht ((shape.levels.getD 0 default).leafB / 8)] at hcap
  rw [ht,hw] at hcap
  subst cap
  obtain ⟨vc,_,rfl,hc,e⟩ := consume [.D 44,.E 2] (by decide) e
  obtain ⟨vt,_,rfl,htr,e⟩ := consume shape.treePart pt e
  obtain ⟨vs,_,rfl,hsp,e⟩ := consume spongeSlice ps e
  obtain ⟨vl,_,rfl,hlk,e⟩ := consume linkSlice pl e
  obtain ⟨vy,_,rfl,hty,e⟩ := consume typedPart2 py e
  obtain ⟨vr,vo,rfl,hr,ho⟩ := consume _ pr e
  change Plain M [.D 44,.E 2] (laneW4 plan capCursor) vc at hc
  change Plain M _ (laneW4 plan treeCursor) _ at htr
  change Plain M _ (laneW4 plan spongeCursor) _ at hsp
  change Plain M _ (laneW4 plan linkCursor) _ at hlk
  change Plain M _ (laneW4 plan typedCursor) _ at hty
  change Plain M _ (laneW4 plan ringCursor) _ at hr
  rw [lc] at hc
  rw [ft,lt] at htr
  rw [fs,ls] at hsp
  rw [fl,ll] at hlk
  rw [fy,ly] at hty
  rw [fr,lr] at hr
  exact ⟨⟨vc,vt,vs,vl,vy,vr,vo,by simp [List.append_assoc],hc,htr,hsp,hlk,hty,hr,ho⟩⟩

end Packed674.Unified.Terminal
