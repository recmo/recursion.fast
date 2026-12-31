import PublicProject76
import PublicSetup76
import ExtractOpening76Sites

namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Columns14 Columns14.PublicTagged
open Opening.Trace Opening.Trace.Route
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

variable {pre : PublicChain.Prefix} {L : Log} {d : Record76 L} {t : Checked}
  {vk c : Digest} {pi : Proof} {X : Coordinates}

theorem Record76.Valid.extracts (valid : d.Valid t vk c pi)
    (laws : PrefixLaws pre) (clean : ¬FullBad L) (hs : isS pi = true) (hb : Cert.isB pi = true)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (g : d.Guarded) (seen : d.Seen X)
    (rel : Rel (accV (program (some t)) vk) c (d.witness X)) :
    ∃ w, extract (some t) ExtractChild76.decoder (terminalCode pre) (project pre) c pi L = some w ∧
      Rel (accV (program (some t)) vk) c w := by
  have len := (valid.disk layout).1
  have cap : pi.size ≤ 8*outCap := by
    unfold PublicPrefix.layout at layout
    split at layout
    · contradiction
    next test =>
      simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at test
      have bound := test.1.2
      rw [ByteArray.size_extract] at bound
      unfold outCap
      omega
  have tv := laws.read len (PublicChain.recovered valid.prefixOk).1
  obtain ⟨e,T₁,T₂,facts⟩ := valid.public_facts pre g layout clean seen tv
  have later := valid.public_later g layout clean
  refine terminal_branch hs hb (by omega)
    ?_
    ?_
  · intro dom
    refine ⟨d.witness X,?_,rel⟩
    unfold terminalCode
    exact public_run_facts facts len clean dom rel
  · exact fun _ => ⟨d.witness X,projected laws clean len cap later facts rel,rel⟩

theorem ready_live (p : ReadyPlan) (laws : PrefixLaws pre)
    (S : Submission) (hv : S.V = Vwith (program (some p.u.template))) (hq : S.qV = qVlvm)
    (vk : Digest) (x : Lvm6.Hdr) :
    LiveRecovery (some p.u.template) (terminalCode pre) (project pre)
      (openingEvents vk x p.flag p.u.template p.u.s p.u.small) vk := by
  constructor
  intro t ht L c pi _ _ clean _ many hs hb layout ok
  cases ht
  obtain ⟨d,valid,g⟩ := guarded_record_of_accept clean hs hb ok
  have ne : L ≠ [] := by
    have hi := Nat.zero_lt_of_lt d.i.isLt
    intro h
    rw [h] at hi
    exact Nat.not_lt_zero _ hi
  obtain ⟨z,live,seen⟩ := valid.visible g
    (Opening76Domain.gridSource vk x p.flag p.u.template p.u.s p.u.small) (many ne)
  exact valid.extracts laws clean hs hb layout g seen (valid.ready_relation (p := p) S hv hq x live)

end Trial.Entry.Public
