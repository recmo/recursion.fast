import PackedAuthenticate
import PackedAmbiguity
import PackedPotential
import PackedOpenings
import DomainBridge

namespace Packed674.Machine
open RecursionFast Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.DomainLog
open scoped NNReal

theorem quiet_short (L : Log) (q : ByteArray) (hs : q.size < 32) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,hge⟩ := isNode4_query_ge32 hi
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at he
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
  rw [← he.1] at hge
  exact Nat.not_le.mpr hs hge

theorem quiet_domain (L : Log) (l : Layer) (p : Nat) : Quiet L (l.domainQuery p) := by
  apply quiet_short
  rw [Layer.request_eq, length_request]
  decide

theorem header_size (l : Layer) (i : Nat) : (l.header i).size = 5 := by
  simp [Layer.header,ByteArray.size]

theorem quiet_leaf (L : Log) (l : Layer) (p : Nat) (row : ByteArray) (hs : row.size = 256) :
    Quiet L (row ++ l.header (l.leaf p)) := by
  intro _ _
  apply not_isNode4_of_qTag1
  rw [qTag,ByteArray.size_append,hs,header_size]
  decide

theorem quiet_pair (L : Log) (l : Layer) (i : Nat) (a b : Digest) :
    Quiet L (l.pair i a b) := by
  intro _ _
  apply not_isNode4_of_qTag1
  unfold qTag Layer.pair
  simp only [ByteArray.size_append,header_size]
  have sz (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
  rw [sz, sz]
  decide

theorem certificate_of_terminal (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 793000)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction terminal (pot vk) vk) :
    CertificateR XB.declared6B (candidate terminal) :=
  certificate_of_ks terminal ok size fun vk => packed_ks terminal vk (law vk) (extract vk)
end Packed674.Machine

namespace Packed674.Wire
open RecursionFast Lvm Lvm6.Balanced.DomainLog

theorem scanned_opening {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat}
    {out : Array Sample} {cur last : Cursor} (stmt : Digest) (π : Proof)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput stmt π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (e : (openRows l root cs poly start ps [] #[] cur).runLog L = some (some (size,out),last)) :
    ∀ p ∈ ps, ∃ x row,
      point (Lvm6.Balanced.Wire.preOutput (scan l.idx) (extractorInput stmt π L)).M l.idx p = some x ∧
      l.Opened root L p row := by
  have ev := (openRows_valid e).2
  clear e
  generalize (#[] : Array Sample) = rows at ev
  induction ev with
  | done => simp
  | @step p ps c rows out x row c' hx _ ho _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨x,row,(Layer.extract_point stmt π L hq ht hp hd l _ ho.1).trans hx,ho⟩
    · exact ih j h

-- Both the point and the exact reconstructed row are determined by the
-- log when there are no competing truncated hashes along these paths.
theorem authenticated_lookup {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {size : Nat} {out : Array Sample}
    (stmt : Digest) (π : Proof)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput stmt π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (hc : ∀ j, 0 < j → j < 2*l.count → ¬ l.Clash L j)
    (h : Success L (authenticate l root cs poly) c (size,out) t) :
    ∃ state nonce ps digest,
      (l.draw state nonce).runLog L = some (some (ps,digest)) ∧ ps.length = l.draws ∧
      ∀ p ∈ ps, ∃ x,
        point (Lvm6.Balanced.Wire.preOutput (scan l.idx) (extractorInput stmt π L)).M l.idx p = some x ∧
        ∃! row, l.Opened root L p row := by
  obtain ⟨state,nonce,ps,digest,u,he,hl,hr,_⟩ := authenticate_valid h
  refine ⟨state,nonce,ps,digest,he,hl,?_⟩
  intro p hmem
  obtain ⟨x,row,hx,ho⟩ := scanned_opening stmt π hq ht hp hd hr p hmem
  refine ⟨x,hx,row,ho,?_⟩
  intro r h'
  exact Layer.opening_unique h' ho (fun j hj hle =>
    hc j hj (lt_of_le_of_lt hle (l.leaf_range p ho.1).2))
end Packed674.Wire
