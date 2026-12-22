import PackedBEEPChallenge

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {p n m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps out : List Nat}

def morePos (l : Layer) : {n : Nat} → Draw n → List Nat → List Nat
  | 0,_,ps => ps.take l.draws
  | _+1,x,ps => morePos l (Fin.tail x) (ps ++ l.positions ⟨(x 0).toArray⟩ 6)

def drawPos (l : Layer) (x : Draw (l.extra+1)) :=
  let b := digestBytes (x 0)
  morePos l (Fin.tail x) (l.positions (b.extract 0 16 ++ b.extract 24 32) 4)

theorem expand_pos (h : (l.expand n a ps).runLog L = some (out,d)) :
    ∃ x : Draw n, Finish L (digestBytes a) d x ∧ morePos l x ps = out := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    exact ⟨fun i => Fin.elim0 i,by rw [Finish,h.2],h.1⟩
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    obtain ⟨x,fin,eq⟩ := ih hr
    refine ⟨consDraw b x,finish_cons hb fin,?_⟩
    rw [morePos,consDraw,Fin.cons_zero,Fin.tail_cons]
    exact eq

theorem draw_pos (h : (l.draw a nonce).runLog L = some (some (ps,d))) :
    ∃ x : Draw (l.extra+1), Finish L (digestBytes a ++ nonce) d x ∧ drawPos l x = ps := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      obtain ⟨x,fin,eq⟩ := expand_pos he
      refine ⟨consDraw b x,finish_cons hb fin,?_⟩
      simp only [drawPos,consDraw,Fin.cons_zero,Fin.tail_cons]
      exact eq
    · cases hr
  · cases h

def positionsAt (t : Log) (p : Nat) (l : Layer) := drawPos l (drawsAt t p (l.extra+1))

theorem Trail.positionsAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+(l.extra+1) ≤ m)
    (endAt : At L v (p+(l.extra+1)) d) (run : (l.draw a nonce).runLog L = some (some (ps,d))) :
    Chain.positionsAt t p l = ps := by
  obtain ⟨x,fin,eq⟩ := draw_pos run
  rw [Chain.positionsAt,h.drawsAt clean fin endAt hi,eq]

end
end Packed674.Machine.Chain
