import PackedBEEPPost

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word) {f : Feed x 4} {g : Dispatch}
variable {L t : Log} {c u : Cursor} {ss : Array Packed674.Sample} {b : Block} {s : LayerState x 4}

def RoundsAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let v₁ := next x 0 s b.first
  let v₂ := next x 1 v₁ b.second
  let v₃ := next x 2 v₂ b.third
  b.first.segment.Assigned L p (priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (tree k) 1) (event₁ x v₁ b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (tree k) 2) (event₂ x v₂ b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (tree k) 3) (event₃ x v₃ b.last.data)

theorem Round.Layout.separate {n j : Nat} {e : Round n} (h : e.Layout L j c u ss)
    (len : c.pending.size % 8 = 0) : e.segment.query.size ≠ 69 ∧ e.segment.query.size ≠ 261 := by
  obtain ⟨v,a,hv,ha,eq,_⟩ := h.payload
  simp only [eq,ByteArray.size_append,hv,ha,show (digestBytes c.st).size = 32 from c.st.size_toArray]
  omega

theorem rounds_assigned (clean : ¬FullBad L) (empty : c.pending = .empty) (layout : b.Layout L c u ss)
    (hist : History L b.first.segment.query t) (post : Posts x f g t.length)
    (ready : Reads x f b.first.segment.query t s b.first.data.cs L) :
    RoundsAssigned x L (schedule (demands g)) s b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_,e₁,e₂,e₃⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have a₁ := Reads.nextRound x (n := 2) (r := b.first) ready r₀ (history_nonempty hist) r₁.decode.1
  rw [← e₁] at a₁
  have a₂ := Reads.nextRound x (n := 1) (r := b.second) a₁ r₁ (history_nonempty h₁) r₂.decode.1
  rw [← e₂] at a₂
  have a₃ := Reads.nextRound x (n := 0) (r := b.third) a₂ r₂ (history_nonempty h₂) r₃.decode.1
  rw [← e₃] at a₃
  refine ⟨?_,?_,?_,?_⟩
  · refine History.fields (n := 5) (s := b.first.segment) hist clean g _ _ (r₀.separate (by rw [empty]; decide)) (event₀_card x _ _) ?_
    intro pre tail eq
    have read := ready pre ([(b.first.segment.query,b.first.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (hist.prefix clean eq)
    rw [post 0 _ _ _ (by change _ = t.length+0; rfl)]
    change (foldTest₀ x f _ _ _).run = _
    simp only [foldTest₀,read,r₀.decode.2]
  · refine History.fields (n := 4) (s := b.second.segment) h₁ clean g _ _ (r₁.separate (by rw [i16])) (event₁_card x _ _) ?_
    intro pre tail eq
    have read := a₁ pre ([(b.second.segment.query,b.second.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₁.prefix clean eq)
    rw [post 1 _ _ _ (by change _ = t.length+6; simp only [trail_length]; omega)]
    change (foldTest₁ x f _ _ _).run = _
    simp only [foldTest₁,feed₁,read,r₁.decode.2]
  · refine History.fields (n := 3) (s := b.third.segment) h₂ clean g _ _ (r₂.separate (by rw [j16])) (event₂_card x _ _) ?_
    intro pre tail eq
    have read := a₂ pre ([(b.third.segment.query,b.third.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₂.prefix clean eq)
    rw [post 2 _ _ _ (by change _ = t.length+11; simp only [trail_length]; omega)]
    change (foldTest₂ x f _ _ _).run = _
    simp only [foldTest₂,feed₂,feed₁,read,r₂.decode.2]
  · refine History.fields (n := 1) (s := b.last.segment) h₃ clean g _ _ (r₃.separate (by rw [l16])) (event₃_card x _ _) ?_
    intro pre tail eq
    have read := a₃ pre ([(b.last.segment.query,b.last.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₃.prefix clean eq)
    rw [post 3 _ _ _ (by change _ = t.length+15; simp only [trail_length]; omega)]
    change (foldTest₃ x f _ _ _).run = _
    simp only [foldTest₃,feed₃,feed₂,feed₁,read,r₃.decode.2]

end
end Packed674.BEEP
