import Relation76
import PublicEndRun76
import PublicFacts76
import PublicOutside76Trace
import PublicOutside76Facts
import PublicOutside76Replay
import PublicOutside76Log
import LiveCertificate76

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Columns14 Columns14.PublicTagged
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Opening.Trace Opening.Trace.Route
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure PrefixLaws (pre : PublicChain.Prefix) : Prop where
  read : ∀ {c : Digest} {pi : Proof} {L : Log} {p : PrefixData},
    19638 ≤ pi.size → recoverPrefix true c pi L = some p →
    PublicChain.Tape c pi p (pre.replayPrefix c pi L)
  stable : ∀ {c : Digest} {pi : Proof} {L R : Log} {p : PrefixData},
    19638 ≤ pi.size → recoverPrefix true c pi L = some p → recoverPrefix true c pi R = some p →
    pre.replayPrefix c pi L = pre.replayPrefix c pi R

def terminalCode (pre : PublicChain.Prefix) := public_terminal pre PublicTagged.finish

def project (pre : PublicChain.Prefix) : Extract := fun c pi L =>
  let inp := extractorInput c pi (PublicOutside.short (pre.replayPrefix c pi L) L c pi)
  decodeWit (semXIR inp.toArray (terminalCode pre) (initStFinal inp)).o.toList

attribute [local irreducible] semXIR decodeWit PublicOutside.short

variable {pre : PublicChain.Prefix} {L : Log} {d : Record76 L} {t : Checked}
  {vk c : Digest} {pi : Proof} {X : Coordinates}

theorem projected (laws : PrefixLaws pre) (clean : ¬FullBad L) (len : 19638 ≤ pi.size)
    (cap : pi.size ≤ 8*outCap) (later : PublicOutside.Later pi L)
    {e : Input.PublicData} {T₁ T₂ : Tup E2 4}
    (h : Input.PublicFacts pre c pi L e (d.message X) T₁ T₂)
    (rel : RecursionFast.Rel (accV (program (some t)) vk) c (d.witness X)) :
    project pre c pi L = some (d.witness X) := by
  let v := pre.replayPrefix c pi L
  let R := PublicOutside.short v L c pi
  obtain ⟨p,hp⟩ := h.prior
  have hr := PublicOutside.prior v hp
  have nd : (L.map Prod.snd).Nodup := by by_contra hn; exact clean (.inr (.inl hn))
  have small : Input.PublicFacts pre c pi R e (d.message X) T₁ T₂ := by
    refine ⟨⟨p,hr⟩,?_,PublicOutside.layer_facts v c later nd h.last,
      PublicOutside.layer_facts v c later nd h.middle,
      PublicOutside.layer_facts v c later nd h.first⟩
    intro k
    rw [laws.stable len hr hp]
    exact PublicOutside.captured v k _ (h.history k)
  exact public_run_facts small len (PublicOutside.clean_short v clean)
    (PublicOutside.short_domain v c clean cap) rel

end Trial.Entry.Public
