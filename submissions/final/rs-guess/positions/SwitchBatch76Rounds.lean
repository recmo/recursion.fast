import SwitchBatch76

-- Recover each transition from its segment at the end of the reversed
-- transcript. The seven-sample first layer stops adding probes after
-- round two. The middle layer adds one more probe in round three.
namespace Trial.Entry.Opening.Trace.Route.SwitchBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] gridSpan Columns14.Internal.schedule

variable {L t : Log} {c w : Cursor} {l : Layer} {cs : Pairs} {target y : FE2}
    {ss samples : Array Sample} {j n price : Nat} {s z : RState} {e : Round n}

theorem decode (h : RoundAt e L l price j c w s z) :
    BEEP.pending (count l j - 6) e.segment.query = c.pending ∧
    BEEP.restore (count l j - 6) s.2.1.toList e.segment = e := by
  obtain ⟨len,_,v,r,hv,hr,he,hd⟩ := h.layout
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  have cap : 6 ≤ count l j := by unfold count; split <;> omega
  obtain ⟨buf,pay⟩ := BEEP.slices (j := count l j-6) c.pending v r c.st (by omega) hr
  rw [← he] at buf pay
  refine ⟨buf,?_⟩
  unfold BEEP.restore
  simp only [a,b,pay,Array.toArray_toList,← hd]

theorem third_run
    (h : Success L (step l (priceAt l 2) s) c (.yield z) w)
    (range : s.2.2.2 = [2:4]) :
    ∃ e : Round (third l), RoundAt e L l (priceAt l 2) 2 c w s z ∧ w.pending.size ≤ 16 ∧
      z.2.1.toList = nextSamples l e w.pending := by
  by_cases ne : l = .first
  · subst l
    obtain ⟨_,e,eq,a,out,empty⟩ := fixed h (j:=2) range (by decide) (by decide)
    cases eq
    exact ⟨e,a,by rw [empty]; decide,out⟩
  · obtain ⟨_,e,eq,a,_,size,out⟩ :=
      live h (j:=2) (m:=0) range (by decide) rfl (by cases l <;> first | contradiction | decide)
    cases eq
    cases l
    · contradiction
    · exact ⟨e,a,size.le,out⟩
    · exact ⟨e,a,size.le,out⟩

theorem take_round (h : RoundAt e L l price j c w s z) (hj : j ≤ 3)
    (start : Track L t c.st) (small : c.pending.size ≤ 16) :
    Track L (trail e.segment.query t e.segment.draw) w.st :=
  (round_track h hj start small).1.finish h.layout.2.1

theorem replay_block (h : Four L l c w samples target cs ss y) (start : Track L t c.st)
    (len : t.length = blockIndex l) (empty : c.pending = .empty) :
    ∃ u, Adds t u (rounds l) ∧ Track L u w.st ∧ w.pending = .empty ∧ PairsAt l u cs ∧
      replay l u samples target = (ss.toList,y.toE2) ∧ ss.size = 9 := by
  obtain ⟨x₁,x₂,x₃,x₄,c₁,c₂,c₃,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨_,e₀,he₀,a₀,_,size₀,out₀⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  cases he₀
  obtain ⟨_,e₁,he₁,a₁,_,size₁,out₁⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  cases he₁
  obtain ⟨e₂,a₂,size₂,out₂⟩ := third_run h₂ a₁.next
  obtain ⟨_,e₃,he₃,a₃,out₃,empty₃⟩ := fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  cases he₃
  have t₀ := take_round a₀ (by decide) start (by rw [empty]; decide)
  have t₁ := take_round a₁ (by decide) t₀ size₀.le
  have t₂ := take_round a₂ (by decide) t₁ size₁.le
  have t₃ := take_round a₃ (by decide) t₂ size₂
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have es : ss = x₄.2.1 := congrArg (fun a => a.2.1) cfg
  have ey : y = x₄.2.2.1 := congrArg (fun a => a.2.2) cfg
  refine ⟨_,?_,t₃,empty₃,?_,?_,?_⟩
  · rw [show rounds l = 6+5+(third l+2)+2 by cases l <;> decide]
    exact ((trail_adds.trans trail_adds).trans trail_adds).trans trail_adds
  · intro u n g
    have b₀ := pair_slot e₀ (t := t) (trail_adds.trans (trail_adds.trans (trail_adds.trans g)))
    have b₁ := pair_slot e₁ (trail_adds.trans (trail_adds.trans g))
    have b₂ := pair_slot e₂ (trail_adds.trans g)
    have b₃ := pair_slot e₃ g
    have tr {m : Nat} {q : ByteArray} {d : Draw m} {u : Log} : (trail q u d).length = u.length + m := trail_adds.len
    simp only [tr,len] at b₀ b₁ b₂ b₃
    have eq₃ : blockIndex l + 6 + 5 + (third l + 2) =
        blockIndex l + (if l == .first then 13 else 15) := by cases l <;> rfl
    rw [eq₃] at b₃
    rw [challenges,b₀,b₁,b₂,b₃,eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]
    rfl
  · simp only [replay,behind_trail,(decode a₀).2,(decode a₁).1,(decode a₂).1,(decode a₃).1,
      ← out₀,← out₁,← out₂,(decode a₁).2,(decode a₂).2,(decode a₃).2,es,ey,out₃,
      a₃.claim,a₂.claim,a₁.claim,a₀.claim,advanceRound]
  · have sz := congrArg List.length out₃
    simp only [Array.length_toList,Round.out,a₃.checks,Adaptive.advance,List.length_map,List.length_zipIdx,
      a₃.layout.1] at sz
    rw [es,sz]
    cases l <;> rfl

end
end Trial.Entry.Opening.Trace.Route.SwitchBatch
