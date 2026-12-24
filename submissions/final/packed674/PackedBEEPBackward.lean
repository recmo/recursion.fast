import PackedBEEPLive

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

structure Settled (L : Log) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) (P : E2[X]) (r : Request) : Prop where
  observed : b.Observed L k
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  holds : passes b.last.out (m := 0) (fun _ => P)
  target : projected b W P = b.claim s.2.1.toE2
  draws : ∃ poly ps last u rows, Anchored L r.state ∧
    ((tree k).draw r.state r.nonce).runLog L = some (some (ps,last)) ∧ ps.length = (tree k).draws ∧
    Evidence (tree k) s.1.1 L b.challenges poly ps u #[] rows ∧
    ∀ x : Position k → Word,
      (∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat) →
      ∀ j : Position k, j.val ∈ ps → ∃ row,
        (tree k).Opened s.1.1 L j.val row ∧ RowFold.result (x j) b.challenges row = P.eval (embed (x j))

variable {L : Log} {k l : Fin 3} {s z : Wire.State} {b : Block} {W : Weight} {P : E2[X]}
    {c t : Cursor} {e : Early} {r : Request}

theorem Settled.endpoint (h : Settled L k s b W P r) (x : Position k → Word)
    (a : LayerState x 4) (hw : a.weight = W) (hc : a.claim = s.2.1.toE2) :
    (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim := by
  rw [projected_eq,endpoint_claim,hw,hc,h.target]

theorem final_settled (h : FinalRun L s z c t b r)
    (eq : projected b W (terminalPoly z.2.2.2.2.2) = z.2.1.toE2) :
    Settled L 2 s b W (terminalPoly z.2.2.2.2.2) r := by
  obtain ⟨ss,u,cap⟩ := h.fold
  obtain ⟨rows,au⟩ := h.auth
  obtain ⟨ps,last,v,anchor,draw,size,ev⟩ := au.draw
  refine ⟨cap.seen,cap.probes,h.holds,eq.trans cap.claim.symm,_,ps,last,v,rows,anchor,draw,size,ev,?_⟩
  exact fun x consistent => sampled x _ consistent ev (fun hn => False.elim (hn rfl))
    (fun _ y => eval132_spec y _ h.size)

def Early.result (e : Early) (k l : Fin 3) (T : Tup E2 4) :=
  polynomial k (interleaved l T) (highE e.tail)

def Early.event (e : Early) (k l : Fin 3) (T : Tup E2 4) (W : Weight) :=
  switchEvent (projected e.block W (e.result k l T) - e.y.toE2) (e.result k l T) e.samples

theorem EarlyRun.price (h : EarlyRun L k s z c t e) (l : Fin 3) (T : Tup E2 4) (W : Weight) :
    (e.event k l T W).card * 2^128 ≤ (9+(tree k).draws) * (2^128)^1 := by
  obtain ⟨u,v,cap,_⟩ := h.fold
  obtain ⟨ps,last,w,_,_,size,ev⟩ := h.auth.draw
  refine switch_count _ _ _ _ ?_
  have count := evidence_count ev
  simp only [Array.size_empty,size] at count
  rw [Early.samples,Array.length_toList,Array.size_append,cap.size]
  omega

theorem early_settled (h : EarlyRun L k s z c t e) (hk : k ≠ 2) (dims : Basis.bits k = 4+Basis.bits l)
    (hw : Ignores (Basis.bits k) W) (T : Tup E2 4) (p : Plan)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg e.groupStart t).Assigned L p (9+(tree k).draws) (e.event k l T W))
    (eq : transmit (Basis.bits l) W e.block e.r e.samples T = z.2.1.toE2) :
    Settled L k s e.block W (e.result k l T) e.request := by
  have safe := group_clear h.group clean live assigned
  rw [h.target] at eq
  obtain ⟨weight,holds,rows⟩ := lower_unbatch k l hk dims e.block W hw T e.r e.y e.tail
    s.2.2.2.2.1 e.ss e.rows safe eq
  obtain ⟨u,v,cap,_⟩ := h.fold
  obtain ⟨ps,last,w,anchor,draw,size,ev⟩ := h.auth.draw
  refine ⟨cap.seen,cap.probes,?_,weight.trans cap.claim.symm,_,ps,last,w,e.rows,anchor,draw,size,ev,?_⟩
  · rw [cap.output]; exact holds
  · have ne : tree k ≠ .last := by fin_cases k <;> first | decide | contradiction
    exact fun x consistent => sampled x _ consistent ev (fun _ => rows) (fun he => False.elim (ne he))

end
end Packed674.BEEP
