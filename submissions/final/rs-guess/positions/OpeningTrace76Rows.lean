import OpeningTrace76Path

-- Adapt the release reader lemmas to the recovered public multipath.
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 10000

def payloadSize (l : Layer) := if l == .first then 224 else 256
def payload (l : Layer) (row : ByteArray) := row.extract 0 (payloadSize l)
def expandPayload (l : Layer) (q : ByteArray) := q ++ Transport.zeros (256 - payloadSize l)
def ValidRow (l : Layer) (row : ByteArray) : Prop :=
  row.size = 256 ∧ expandPayload l (payload l row) = row

theorem payload_size (l : Layer) {row : ByteArray} (hs : row.size = 256) :
    (payload l row).size = payloadSize l := by
  rw [payload,ByteArray.size_extract,hs]; cases l <;> decide

def Opened (l : Layer) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < sites l ∧ ValidRow l row ∧ ∃ d, (payload l row ++ header l (leaf l p),d) ∈ L ∧
    Linked l root L (leaf l p) d

theorem row12_valid {c t : Cursor} {row : ByteArray} (h : row12 c = some (row,t)) :
    Columns14.Reader.row14 c = some (row,t) ∧ ValidRow .first row := by
  unfold row12 at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨r,u⟩,read,_,ok,ret⟩ := h
  change some (r,u) = some (row,t) at ret
  cases ret
  exact ⟨read,Columns14.Reader.row14_valid read⟩

inductive Evidence (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence l root L cs poly [] c rows rows
  | step {p ps c rows out x row c'} :
      (l.point p).runLog L = some x →
      readRow l cs poly x c = some (row,c') →
      Opened l root L p row →
      Evidence l root L cs poly ps c' (collect l cs x row rows) out →
      Evidence l root L cs poly (p::ps) c rows out




theorem read_trial_row {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then Columns14.Reader.row14 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) := by
  split at h
  · next he =>
    have : l = .first := beq_iff_eq.mp he
    subst l
    have hv : Layer.first.ValidRow row := Columns14.Reader.row14_valid h
    simp [Columns14.Reader.row14,guard] at h
    split at h <;> simp_all
    split at h <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    simp_all [Packed674.Wire.readRow,guard]
  · exact h

theorem read_row {l : Layer} {cs : Pairs} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then row12 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) ∧ ValidRow l row := by
  cases l
  · obtain ⟨hr,valid⟩ := row12_valid h
    exact ⟨read_trial_row (l := .first) hr,valid⟩
  · exact ⟨h,readRow_size (l := .middle) h⟩
  · exact ⟨h,readRow_size (l := .last) h⟩

theorem trialOpenRows_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),c')) :
    Valid l root L live ∧ Evidence l root L cs poly ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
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
          obtain ⟨hl,vl⟩ := insert_valid hy v

          obtain ⟨hrow,valid⟩ := read_row hrow
          exact ⟨vl,.step hx hrow ⟨hp,valid,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}


theorem rows_state {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl⟩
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
          obtain ⟨a,b,k⟩ := ih hs
          obtain ⟨f,g⟩ := readRow_state (read_row hrow).1
          exact ⟨a.trans f,b.trans g,k⟩
    · cases e

end Trial.Entry.Opening.Trace.Auth
