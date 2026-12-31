import ExtractOpening76Guards
import OpeningTrace76Issued

namespace Trial.Entry.Public.Record76
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP
open Trial.Entry.Opening Trial.Entry.Opening.Trace Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters Polynomial Machine Finset Lvm6.Balanced
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Opening76Domain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 22000
attribute [local irreducible] keys Opening76Domain.maskLimit Opening76Domain.projected excluded

structure Sites (l : Layer) (L pre : Log) (root : Digest) (cs : Pairs) (P : E2[X]) (T : Tup E2 4)
    (x : Fin (Opening.sites l) → Word) : Prop where
  degree : DegLE (Recovery.degree (index l)) T
  points : ∀ j : Fin (Opening.sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 16 x
  enough : Rows.quota (index l) + 15 + Future.slack l ≤ (Auth.matchedSites l pre root x cs P).card
  hidden : ((Auth.matchedSites l pre root x cs P).filter fun j =>
    (l.point j.val).runLog L = none).card ≤ Future.slack l
  errors : Domain.Matches x (Auth.data l pre root) (Auth.matchedSites l pre root x cs P) T

variable {L : Log} {d : Record76 L} {t : Checked} {vk stmt : Digest} {pi : Proof}
  {l : Layer} {z : Table.Assignment keys} {e : Events} {w : Weight}
  {cut : Nat} {s : PartialOpening} {cs : Pairs} {P : E2[X]}

theorem sites_of_returned (live : Live e L z)
    (h : Returned L (points z) l cut s w cs P)
    (vis : HiddenOK l (L.take cut) L s.next.1 z cs P) :
    Sites l L (L.take cut) s.next.1 cs P (Route.message (points z) l (L.take cut) s.next.1 s.next.2)
      (points z l) := by
  obtain ⟨deg,_,rows,size⟩ := h
  refine ⟨fun i => (deg i).trans ?_,?_,(clean_points live.good).2.2.2 l,?_,vis,rows⟩
  · cases l <;> decide
  · exact live.safe.consistent l
  · exact le_trans (by cases l <;> decide) size

def middleMessage (d : Record76 L) (X : Coordinates) :=
  Route.message X .middle (L.take (d.j.val+1)) d.u.j.next.1 d.u.j.next.2

def lastMessage (d : Record76 L) (X : Coordinates) :=
  Route.message X .last (L.take (d.k.val+1)) d.u.k.next.1 d.u.k.next.2

structure Seen (d : Record76 L) (X : Coordinates) : Prop where
  first : Sites .first L (L.take (d.i.val+1)) d.s.cap d.a
    (earlyPoly X .first (L.take (d.j.val+1)) d.u.j.next d.u.d.high) (d.message X) (X .first)
  middle : Sites .middle L (L.take (d.j.val+1)) d.u.j.next.1 d.b
    (earlyPoly X .middle (L.take (d.k.val+1)) d.u.k.next d.u.e.high) (d.middleMessage X) (X .middle)
  last : Sites .last L (L.take (d.k.val+1)) d.u.k.next.1 d.v.cs
    (terminalPoly (tailPoly d.v.high)) (d.lastMessage X) (X .last)

theorem Valid.visible (ok : d.Valid t vk stmt pi) (g : d.Guarded)
    (grid : GridSource) (h : Many (scheduled vk t.val grid) L) :
    ∃ z, Live (scheduled vk t.val grid) L z ∧ d.Seen (points z) := by
  obtain ⟨u,live,vis⟩ := h.visible (visibility ok g)
  obtain ⟨_,_,_,_,auth,draw,poly⟩ := ok.tail
  have events := Route.issued grid ok live
  have few := (clean_points live.good).2.2.2
  have bound := draw.terminal live.safe ok.root₂.atRoot poly
  have tail := ok.blocks.terminal (W := d.weight) ok.front ok.tests auth bound (few .last) events.last
  have mid := ok.blocks.middle live.safe ok.root₁ ok.root₂ tail events.midMix (few .middle) events.mid
  have fst := ok.blocks.initial live.safe ok.root₀ ok.root₁ (front_tail _ _) mid events.firstMix (few .first) events.first
  have v₀ := vis .first
  have v₁ := vis .middle
  have v₂ := vis .last
  simp only [Visibility.visible,visibility] at v₀ v₁ v₂
  exact ⟨_,live,sites_of_returned live fst v₀,sites_of_returned live mid v₁,
    sites_of_returned live tail v₂⟩

end
end Trial.Entry.Public.Record76
