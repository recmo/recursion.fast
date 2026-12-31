import OpeningTrace76Transit

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Packed674 Packed674.Wire
open _root_.Trial.Entry.Opening.Trace.Auth
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

theorem rows_buffer {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨hk,sz,pending⟩ := readRow_offsets (read_row hrow).1
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state (read_row hrow).1).2
          have nextBuf : cur.pending = if l == .last then ByteArray.empty else
              cur.pi.extract start cur.k := by
            rw [pending,buf,pi]
            split
            · rfl
            · exact Lvm6.Inner4Ary.Node.extract_append_extract _ le step sz
          obtain ⟨bound,k,b⟩ := ih hs (le.trans step) nextBuf
          rw [pi] at b bound
          refine ⟨fun _ => bound sz,?_,b⟩
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e

variable {u : Log} {a d : Digest} {n : Nat} {ps zs : List Nat}

theorem more_track (h : (morePositions l n a ps).runLog L = some (zs,d))
    (start : Track L u a) : ∃ v, Adds u v n ∧ Track L v d := by
  induction n generalizing u a ps with
  | zero =>
    rw [morePositions,OProg.runLog] at h
    cases h
    exact ⟨_,Adds.refl _,start⟩
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,mem,next⟩ := Layer.query_inv h
    have cap : (digestBytes a ++ ByteArray.empty).size ≤ queryCap := by
      rw [ByteArray.append_empty,show (digestBytes a).size = 32 from a.size_toArray]
      decide
    obtain ⟨v,g,finish⟩ := ih next (start.step cap (by rw [ByteArray.append_empty]; exact mem))
    refine ⟨v,?_,finish⟩
    rw [Nat.add_comm]
    exact (Adds.step _ _).trans g

theorem draw_hist (start : Track L u c.st) : History L (request c) u := by
  apply start.atQuery
  rw [ByteArray.size_append,ByteArray.size_extract,show (digestBytes c.st).size = 32 from c.st.size_toArray]
  unfold queryCap
  omega

theorem draw_track (ne : l ≠ .last) (h : Openings L l root cs poly c (size,out) t)
    (start : Track L u c.st) : ∃ v, Adds u v 3 ∧ Track L v t.st := by
  obtain ⟨_,_,draw,_⟩ := h
  unfold trialDraw at draw
  split at draw
  · obtain ⟨b,mem,next⟩ := Layer.query_inv draw
    dsimp only at next
    split at next
    · obtain ⟨⟨zs,d⟩,more,eq⟩ := bind_inv next
      change some (some (zs,d)) = some (some (_,t.st)) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Option.some.inj eq))
      rw [ite_eq_right (show ¬(l == .last) = true by simp [ne])] at more
      obtain ⟨v,g,finish⟩ := more_track more ((draw_hist start).step mem)
      exact ⟨v,(Adds.step _ _).trans g,finish⟩
    · cases next
  · cases draw

theorem rows_bound (run : Success L (trialRows l root cs poly) c (size,out) t)
    (empty : c.pending = .empty) : t.pending.size ≤ 8192 := by
  obtain ⟨_,_,ps,d,read,_,len,h⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨_,k,buf⟩ := rows_buffer h le_rfl (by simp [empty])
  rw [buf]
  split
  · decide
  · rw [ByteArray.size_extract,k,len]
    dsimp only
    have small : queries l * rowBytes l ≤ 8192 := by cases l <;> decide
    omega

end
end Trial.Entry.Opening.Trace.Route
