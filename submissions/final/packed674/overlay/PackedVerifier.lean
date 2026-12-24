import PackedHighGuard
import CompactBCert
import PackedFront
import CombinedWire
import Lvm6VS1W

namespace Packed674
open RecursionFast Lvm Lvm.T Lvm6

-- The old fixed-size test is specific to its three WHIR trees. Enforce
-- the query budget even on malformed inputs of the variable-size format.
def limit : Nat → OProg Bool → OProg Bool
  | _, .ret b => .ret b
  | 0, .query _ _ => .ret false
  | n+1, .query q k => .query q fun d => limit n (k d)

theorem limit_queries (H : ByteArray → Digest) (n : Nat) (p : OProg Bool) :
    ((limit n p).queries H).length ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [limit,OProg.queries]
  | succ n ih => cases p <;> simp [limit,OProg.queries,ih]

theorem limit_accept (L : Log) (p : OProg Bool) (n : Nat)
    (h : (limit n p).runLog L = some true) : p.runLog L = some true := by
  induction n generalizing p with
  | zero => cases p <;> simp_all [limit,OProg.runLog]
  | succ n ih =>
    cases p with
    | ret b => exact h
    | query q k =>
      simp only [limit,OProg.runLog] at h ⊢
      cases e : L.find? (fun x => decide (x.1 = q)) <;> simp [e] at h ⊢
      exact ih _ h

def succinct : SProg := fun vk c pi =>
  if Cert.isB pi then
    -- Check the key at the same offset used by the extractor search branch.
    if V.flagB = true ∧ 0 < pi.size ∧ CompactB.hdrKey6BC pi = vk ∧ highGuard pi = true then limit qVlvm (Front.verify vk c pi) else .ret false
  else CombinedWire.VScFinal vk c pi

def verifier := VTw.VwithS succinct

theorem inner_unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    succinct vk c pi = CombinedWire.VScFinal vk c pi := by simp [succinct,h]

theorem queries (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((verifier vk c pi).queries H).length ≤ qVlvm := by
  rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq]
  refine V_queries_le succinct H ?_ vk c pi
  intro v d p _
  unfold succinct
  split
  · split
    · exact limit_queries H _ _
    · exact Nat.zero_le _
  · exact CombinedWire.queries_VScFinal H v d p

-- Applies to any candidate pairing this V with the inherited honest
-- witness-sending prover. No extractor or soundness claim is assumed.
theorem completeness (S : Submission) (hV : S.V = verifier) (hq : S.qV = qVlvm)
    (hP : S.P = fun _ _ w => .ret (WitnessSending.encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 := by
  rw [verifier,VTw.VwithS_eq,VTw.VwithT_eq] at hV
  exact Lvm.T.complete succinct S hV hq hP vk
end Packed674
