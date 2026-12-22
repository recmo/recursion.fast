import PackedWalk
import PackedSeed
import Batteries.Tactic.OpenPrivate
open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot

namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS
set_option maxRecDepth 5000

theorem seed_window (c : Cursor) (hn : c.k + 40 ≤ c.pi.size)
    (hs : (seedQuery c).size ≤ queryCap) : InWins (seedRoot c) (seedQuery c) := by
  let cap := c.pi.extract c.k (c.k+32)
  let nonce := c.pi.extract (c.k+32) (c.k+40)
  have hc : cap.size = 32 := by unfold cap; rw [ByteArray.size_extract]; omega
  have h8 : nonce.size = 8 := by unfold nonce; rw [ByteArray.size_extract]; omega
  have root : (seedRoot c).toList = cap.data.toList := by
    apply List.ext_getElem
    · simp [show cap.data.size = 32 from hc]
    intro i hi hj
    have hl : i < cap.size := by simpa using hj
    simp only [seedRoot,Vector.getElem_toList,Vector.getElem_ofFn]
    exact getElem!_pos cap i hl
  change InWins _ (digestBytes c.st ++ ((c.pending ++ cap) ++ nonce))
  rw [Lvm6.UnifiedPot.digestBytes_eq_toQ]
  apply Scheme.inWins_of_inMsg
  · change 32 + (c.pending ++ cap ++ nonce).size ≤ queryCap
    change (digestBytes c.st ++ ((c.pending ++ cap) ++ nonce)).size ≤ queryCap at hs
    rw [ByteArray.size_append,show (digestBytes c.st).size = 32 from c.st.size_toArray] at hs
    exact hs
  · left
    have hl : nonce.data.toList.length = 8 := by simpa using h8
    rw [ByteArray.data_append,ByteArray.data_append,Array.toList_append,Array.toList_append,← root,
      List.append_assoc,List.length_append,List.length_append,Vector.length_toList,hl]
    refine ⟨by omega,?_⟩
    rw [show c.pending.data.toList.length + (32 + 8) - 40 = c.pending.data.toList.length by omega,
      List.drop_left,Scheme.dg_toList_append]

theorem seed_before {L : Log} (c : Cursor) (hn : c.k+40 ≤ c.pi.size)
    (hs : (seedQuery c).size ≤ queryCap) (hb : ¬ FullBad L) (i : Fin L.length)
    (hi : L[i.val].1 = seedQuery c) {q : ByteArray} (hq : (q,seedRoot c) ∈ L) :
    (q,seedRoot c) ∈ L.take i.val := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hq
  have early : j < i.val := by
    by_contra! h
    apply hb
    right; right
    refine ⟨i.val,j,h,hj,?_⟩
    rw [hi,e]
    exact seed_window c hn hs
  have ht : j < (L.take i.val).length := by simp; omega
  exact List.mem_iff_getElem.mpr ⟨j,ht,by rwa [List.getElem_take]⟩

end Packed674.Wire

namespace Packed674.Layer
open RecursionFast

def NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = l.pair i x y) ∨ ∃ row : ByteArray, row.size = 256 ∧ q = row ++ l.header i

def LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, l.NodeRequest child q ∧ (l.pair i a b,d) ∈ L.take cutoff ∧ l.Linked root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))

variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}

theorem Linked.freeze (link : l.Linked root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2^s = j → 0 < j → ¬l.LateEdge root L cutoff j)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) :
    l.Linked root (L.take cutoff) i d ∧ ∀ q, l.NodeRequest i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩

theorem Opened.freeze {row : ByteArray} (op : l.Opened root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, l.leaf p / 2^s = j → 0 < j → ¬l.LateEdge root L cutoff j) :
    l.Opened root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := hl.freeze early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨row,hr,rfl⟩) hm,h⟩

end Packed674.Layer

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Packed674.Wire
set_option maxRecDepth 5000

structure FrozenRoot (l : Layer) (L : Log) (root : Digest) (i : Fin L.length) : Prop where
  chain : Chain L L[i.val].1
  paid : ticket L[i.val].2 < fee (seedPrice l)
  unique : ∀ j : Fin L.length, L[j.val].1 = L[i.val].1 → j = i
  early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take i.val

theorem frozen_seed {L : Log} {l : Layer} {initial : Digest × Array Sample}
    {c t : Cursor} (h : Success L (seed l) c initial t) (ha : Anchored L c.st)
    (hb : ¬ FullBad L) (size : c.pending.size + 72 ≤ queryCap) :
    ∃ i : Fin L.length, FrozenRoot l L initial.1 i := by
  obtain ⟨root,chain,hn,i,hi,paid,unique⟩ := seed_cutoff h ha (Classical.byContradiction fun e => hb (.inl e))
  have hs : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    omega
  rw [root]
  refine ⟨i,?_,paid,?_,fun _ hq => seed_before c hn hs hb i hi hq⟩
  · rwa [hi]
  · rwa [hi]

theorem LiveTranscript.first_root {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    ∃ front initial t i, Front.expand pi = some front ∧
      (Front.afterSeed front t initial).runLog L = some true ∧
      FrozenRoot .first L initial.1 i := by
  obtain ⟨front,_,st,t,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  exact ⟨front,initial,t,i,he,rest,frozen⟩

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 5000

theorem FrozenRoot.lookup {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3}
    (r : Reader c π L) (atSeed : FrozenRoot (tree k) L root ⟨r.cutoff,r.hc⟩)
    (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M)
    (j : Nat) (hj : rd s.M cursor = toWord j) (row : ByteArray)
    (op : (tree k).Opened root L j row) (hc : (tree k).Clear r root j)
    (early : ∀ shift i, (tree k).leaf j / 2^shift = i → 0 < i →
      ¬ (tree k).LateEdge root L r.cutoff i) :
    let v := semXIR (crTape c π L) (locate k) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf j) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size :=
  locate_sem s hs st j hj row (op.freeze atSeed.early early) hc

end Packed674.Machine
