import PackedPaths
import PackedTranscript

namespace Packed674.Wire
open RecursionFast Lvm

-- The list of draws is ordered and includes repetitions. Every point
-- is read from the same log that contains the full reconstructed leaf.
inductive Evidence (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence l root L cs poly [] c rows rows
  | step {p ps c rows out x row c'} :
      (l.point p).runLog L = some x →
      readRow l cs poly x c = some (row,c') →
      l.Opened root L p row →
      Evidence l root L cs poly ps c' (collect l cs x row rows) out →
      Evidence l root L cs poly (p::ps) c rows out

theorem bind_inv {α β : Type} {L : Log} {p : OProg α} {f : α → OProg β} {z : β}
    (e : (p.bind f).runLog L = some z) :
    ∃ x, p.runLog L = some x ∧ (f x).runLog L = some z := by
  induction p with
  | ret a => exact ⟨a,rfl,e⟩
  | query q k ih =>
    simp only [OProg.bind,OProg.runLog] at e ⊢
    cases he : L.find? (fun x => decide (x.1 = q)) with
    | none => simp [he] at e
    | some a =>
      simp only [he,Option.bind_some] at e ⊢
      exact ih _ e

theorem readRow_size {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {x : Nat} {c c' : Cursor} {row : ByteArray}
    (e : readRow l cs poly x c = some (row,c')) : row.size = 256 := by
  cases l <;> simp [readRow,guard] at e <;> split at e <;> simp_all [Option.bind_eq_some_iff] <;>
    (rw [← e.1]; simp; omega)

theorem openRows_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),c')) :
    l.Valid root L live ∧ Evidence l root L cs poly ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨Layer.ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [openRows] at e
    split at e
    · next hp =>
      obtain ⟨x,hx,hr⟩ := bind_inv e
      split at hr
      · simp [OProg.runLog] at hr
      next row cur hrow =>
        obtain ⟨d,hd,hs⟩ := Layer.query_inv hr
        split at hs
        · simp [OProg.runLog] at hs
        next ys hy =>
          obtain ⟨v,ev⟩ := ih hs
          obtain ⟨hl,vl⟩ := Layer.insert_valid hy v
          exact ⟨vl,.step hx hrow ⟨hp,readRow_size hrow,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e
end Packed674.Wire
