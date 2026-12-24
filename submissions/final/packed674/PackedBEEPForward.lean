import PackedBEEPSequence

namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

set_option maxHeartbeats 1500000

variable {k : Fin 3} (x : Position k → Word)

theorem event₀_card (s : LayerState x 4) (r : RoundData) :
    (event₀ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 0 * (2^128)^6 := by
  have hp := prices k 0
  change Wire.priceAt (tree k) 0 = cuts k 0 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₁_card (s : LayerState x 3) (r : RoundData) :
    (event₁ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 1 * (2^128)^5 := by
  have hp := prices k 1
  change Wire.priceAt (tree k) 1 = cuts k 1 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₂_card (s : LayerState x 2) (r : RoundData) :
    (event₂ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 2 * (2^128)^4 := by
  have hp := prices k 2
  change Wire.priceAt (tree k) 2 = cuts k 2 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₃_card (s : LayerState x 1) (r : RoundData) :
    (event₃ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 3 * (2^128)^2 := by
  have hp := prices k 3
  change Wire.priceAt (tree k) 3 = cuts k 3 + 2 + 0 at hp
  rw [hp,Nat.add_zero]
  exact final_card _ _ _ _ _ _ _

theorem forward (s : LayerState x 4) (b : Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) s b.first.data.cs) :
    safe (Charts.domain x) (Recovery.degree k) (agreement k + 6) (endpoint x s b) b.last.out := by
  obtain ⟨seed,first,second,third,last⟩ := obs
  obtain ⟨⟨events,sub,initialFact⟩,test₀,test₁,test₂,test₃⟩ := scheduled
  have ready := seed_clear (floor k 0) x s b.first.data b.seed.fields b.probes
    (fun h => Segment.clear seed clean live initialFact (sub h))
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let D := Charts.domain x
  let d := Recovery.degree k
  let g := Wire.seedPrice (tree k)
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (floor k 0) (k := 6) (cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (floor k 1) (k := 7) (cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (floor k 2) (k := 8) (cuts k 2) g (tail₂ k) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  exact final_clear D d (floor k 3) 9 (cuts k 3) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

theorem good (s : LayerState x 4) (b : Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) s b.first.data.cs)
    (P : Tup E2 0) (deg : DegLE (Recovery.degree k) P) (holds : passes b.last.out P)
    (eq : (endpoint x s b).weight P = (endpoint x s b).claim)
    (enough : agreement k + 6 ≤ (agree (Charts.domain x) P
      (foldsQ (Charts.domain x) (m := 0) 4 (b.challenges.toList.map roundOf) s.word)).card) :
    ¬pulls (Charts.domain x) (m := 0) (floor k) (Recovery.degree k) 0 4
        (b.challenges.toList.map roundOf) s.word s.reject P := by
  have inv := forward x s b obs clean live scheduled start
  exact close _ _ _ (endpoint x s b) b.last.out P inv deg enough holds eq

end
end Packed674.BEEP
