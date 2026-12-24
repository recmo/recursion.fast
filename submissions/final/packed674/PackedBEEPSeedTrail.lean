import PackedHistoryTrail
import PackedBEEPSqueeze

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L t : Log} {q : ByteArray} {n p m : Nat} {s d : Digest} {v : Proof}

theorem prior_at (clean : ¬FullBad L) (a : At L v (p+1+1) d) (h : (digestBytes s,d) ∈ L) :
    At L v (p+1) s := by
  obtain ⟨z,e,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target v (p+1) z = digestBytes s at eq
  rw [target,ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique,by omega,e⟩

theorem at_draw (clean : ¬FullBad L) {x : Draw n} (fin : Finish L q d x)
    (a : At L v (p+n) d) (i : Fin n) : At L v (p+i.val+1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p+1) fin.2 (by rwa [show p+1+(n+1) = p+(n+1+1) by omega]) 0
        have g := fin.2
        rw [Finish] at g
        exact prior_at clean h g.1
    | succ i =>
      have h := ih (p := p+1) fin.2 (by rwa [show p+1+n = p+(n+1) by omega]) i
      rw [Fin.val_succ,show p+(i.val+1)+1 = p+1+i.val+1 by omega]
      exact h

def drawsAt (t : Log) (p n : Nat) : Draw n :=
  fun i => (t.reverse[p+i.val]?.getD default).2

def seedBuffer (t : Log) (p : Nat) : ByteArray :=
  (t.reverse[p+30]?.getD default).1.extract 32 128

theorem Trail.drawsAt (h : Trail L v t m s) (clean : ¬FullBad L) {x : Draw n}
    (fin : Finish L q d x) (a : At L v (p+n) d) (hi : p+n ≤ m) :
    Chain.drawsAt t p n = x := by
  funext i
  obtain ⟨z,u,hz,hu⟩ := h.data (p+i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw clean fin a i).answer)
  rw [Chain.drawsAt,hz,e]
  rfl

theorem Trail.seedBuffer (h : Trail L v t m s) (hi : p+30 < m) :
    Chain.seedBuffer t p = (piece v (span (p+30))).extract 0 96 := by
  obtain ⟨z,u,hz,_⟩ := h.data (p+30) hi
  rw [Chain.seedBuffer,hz,Option.getD_some,target,ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]

end Packed674.Machine.Chain
