import OpeningTrace76Anchor

namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open Packed674.Machine.Chain (queryAt queryAt_mem)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def gridSpan := (Columns14.Internal.schedule.flatMap Grid.atoms).count 0

def seedIndex : Layer → Nat
  | .first => 2
  | .middle => 2+35+gridSpan+1+15
  | .last => 2+35+gridSpan+1+15+30+1+3+1+17

def blockIndex : Layer → Nat
  | .first => 2+35+gridSpan+1
  | .middle => seedIndex .middle + 30+1+3+1
  | .last => seedIndex .last + 30+1+3+1

def drawIndex : Layer → Nat
  | .first => seedIndex .middle+30+1
  | .middle => seedIndex .last+30+1
  | .last => blockIndex .last+17+1

def rootAt (l : Layer) (t : Log) : Digest :=
  let q := queryAt t (seedIndex l)
  win q (q.size-40)

def roots : Opening76Bank.Roots := fun l pre q => rootAt l (history pre q)

structure SeedSlot (l : Layer) (t : Log) (root : Digest) : Prop where
  placed : ∃ q d, Slot t (seedIndex l) q d ∧ win q (q.size-40) = root ∧ InWins root q

variable {l : Layer} {L t u pre tail : Log} {n i : Nat} {q : ByteArray} {d root : Digest}

theorem SeedSlot.next (h : SeedSlot l t root) (g : Adds t u n) : SeedSlot l u root := by
  obtain ⟨r,a,slot,read,win⟩ := h.placed
  exact ⟨r,a,slot.next g,read,win⟩

theorem SeedSlot.rootAt_eq (h : SeedSlot l t root) : rootAt l t = root := by
  obtain ⟨r,a,slot,read,_⟩ := h.placed
  simpa only [rootAt,queryAt,Slot,show t.reverse[seedIndex l]? = some (r,a) from slot,
    Option.getD_some] using read

theorem SeedSlot.prefix (h : SeedSlot l t root) (hist : History L q t)
    (clean : ¬FullBad L) (log : L = (pre ++ [(q,d)]) ++ tail) :
    roots l pre q = root ∧ ∃ r, InWins root r ∧ ∃ a, (r,a) ∈ pre := by
  have past := hist.prefix clean log
  have ok : ¬FullBad pre := by
    subst L
    exact not_fullBad_of_append (not_fullBad_of_append clean)
  refine ⟨?_,?_⟩
  · rw [roots,past.canonical ok,h.rootAt_eq]
  · obtain ⟨r,a,slot,_,win⟩ := h.placed
    exact ⟨r,win,a,past.sub _ slot.mem⟩

theorem SeedSlot.before (h : SeedSlot l t root) (hist : History L q t)
    (clean : ¬FullBad L) (log : L = (pre ++ [(q,d)]) ++ tail)
    {j : Fin L.length} (atRoot : L[j.val].2 = root) :
    j.val < pre.length ∧ roots l pre q = root := by
  obtain ⟨eq,r,win,a,mem⟩ := h.prefix hist clean log
  refine ⟨?_,eq⟩
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp mem
  have ki : k < L.length := by rw [log]; simp; omega
  have kr : L[k] = (r,a) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem ki,log,List.append_assoc,List.getElem?_append_left hk,List.getElem?_eq_getElem hk,he]
  by_contra! late
  apply clean
  right; right
  refine ⟨k,j.val,by omega,j.isLt,?_⟩
  rwa [atRoot,kr]

end
end Trial.Entry.Opening.Trace.Route
