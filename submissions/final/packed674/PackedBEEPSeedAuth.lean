import PackedBEEPSeedOffsets

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {m p : Nat} {s : Digest} {v π front : Proof}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c : Wire.Cursor}

attribute [local irreducible] span
theorem auth_piece {r : Request} {root : Digest} {b : Block}
    {poly : Array FE2} {rows : Array Packed674.Sample}
    (clean : ¬FullBad L) (a : At L v (p+30+1) r.state)
    (auth : Auth L k root b poly rows r) :
    piece v (span (p+30)) = r.cursor.pending := by
  obtain ⟨z,_,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target v (p+30) z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target,ite_eq_right (by omega)] at eq
  exact (previous_eq eq).2

theorem Trail.after_seed {e : Early} {st z : Wire.State} {q : ByteArray}
    {root : Digest} {poly : Array FE2}
    (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : e.Seeds L k l st z c q) (auth : Auth L k root e.block poly e.rows e.request)
    (a : At L v (p+30) e.request.cursor.st) (b : At L v (p+30+1) e.request.state) :
    Chain.samplesAt t p = z.1.2 := by
  obtain ⟨_,_,_,_,run,_⟩ := seed
  refine h.samplesAt clean hi run a ?_
  rw [auth_piece clean b auth,← (Wire.seed_run run.source.1 run.source.2).2.2.2,ByteArray.extract_zero_size]

theorem Trail.first_samples {u : Wire.Cursor}
    (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : 32 < m) (seed : Seeded L 0 initial c u) (a : At L v 32 u.st)
    (buf : u.pending = π.extract 6264 6360) :
    Chain.samplesAt t 2 = initial.2 :=
  by
    have hp : seedIndex 0 = 2 := rfl
    have hs : sampleOffset 0 = 6264 := rfl
    rw [← hp]
    exact h.seed_samples (k := 0) clean view (by rw [hp]; exact hi) seed
      (by rw [hp]; exact a) (by rw [hs]; exact buf)

end
end Packed674.Machine.Chain
