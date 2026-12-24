import PackedFutureRun

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def more (l : Layer) (bad : List Nat → Prop) : Nat → Digest → List Nat → Future
  | 0,_,ps => .done (decide (bad (ps.take l.draws)))
  | n+1,d,ps => .ask (digestBytes d) fun b =>
      more l bad n b (ps ++ l.positions ⟨b.toArray⟩ 6)

def draw (l : Layer) (bad : List Nat → Prop) (d : Digest) : Future :=
  let a := ByteArray.mk d.toArray
  if Wire.ticket d < l.threshold then
    more l bad l.extra d (l.positions (a.extract 0 16 ++ a.extract 24 32) 4)
  else .done false

variable {l : Layer} {pre tail : Log} {q : ByteArray} {a : Digest}

theorem more_run (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (h : (l.expand n a ps).runLog ((pre ++ [(q,a)]) ++ tail) = some (out,last)) :
    run (more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [Layer.expand,OProg.runLog] at h
    cases h
    rw [more,run_done]
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have later := answer_later clean (b := b) (by rw [ByteArray.append_empty]; exact mem)
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at unique
    rw [more,ByteArray.append_empty,run_answer _ _ _ _ _ (by simpa only [ByteArray.append_empty] using unique.2.1)]
    rw [← List.append_assoc,show (digestBytes a ++ ByteArray.empty,b)::ys =
      [(digestBytes a ++ ByteArray.empty,b)] ++ ys from rfl,← List.append_assoc] at clean hb
    exact ih _ clean hb

theorem draw_run (bad : List Nat → Prop) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (l.draw state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    run (draw l bad a) tail = .done (decide (bad out)) := by
  subst q
  unfold Layer.draw at h
  split at h
  next =>
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce,a) ∈ (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail := by simp
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map,List.getElem_map,ei,ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b
    dsimp only at hb
    split at hb
    next paid =>
      obtain ⟨v,hv,ret⟩ := Wire.bind_inv hb
      change some (some v) = some (some (out,last)) at ret
      cases ret
      unfold draw
      dsimp only
      rw [ite_eq_left (show Wire.ticket a < l.threshold from paid)]
      exact more_run bad _ _ clean hv
    next => cases hb
  next => cases h

end
end Packed674.Machine.Future
