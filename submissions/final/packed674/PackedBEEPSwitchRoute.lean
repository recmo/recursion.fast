import PackedBEEPLaterMix

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}
    {v π : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

theorem early_group_cap (run : EarlyRun L k st z c w e) :
    (groupSeg e.groupStart w).query.size ≤ queryCap := by
  obtain ⟨_,auth⟩ := run.authLink
  obtain ⟨len,buf⟩ := auth_offsets auth
  have limit : (tree k).draws * rowBytes (tree k) ≤ 5376 := by fin_cases k <;> decide
  have sz : e.groupStart.pending.size ≤ 5376 := by
    rw [buf]
    split
    · decide
    · rw [ByteArray.size_extract]; omega
  have hd : (digestBytes e.groupStart.st).size = 32 := e.groupStart.st.size_toArray
  simp only [groupSeg,ByteArray.size_append,ByteArray.size_extract,hd,queryCap]
  omega

attribute [local irreducible] Routing.issue Early.event Early.result rowsBefore BEEP.select
theorem switch_assigned (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (r : Routing u) (i : Fin (maskLimit u)) (prior : Log → Weight × E2) (W : Weight)
    (post : r.mix l = laterMix u k l prior)
    (run : EarlyRun L k st z c w e) {q' : ByteArray} (seed : e.Seeds L k l st z c q')
    (late : seedIndex l+30 < mixIndex l)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (b : At L v (seedIndex l+30+1) e.request.state)
    (g : At L v (mixIndex l) e.groupStart.st)
    {j : Fin L.length} (entry : RootEntry (tree l) L z.1.1 j)
    {reader : Nat} (cut : reader = j.val+1)
    (input : ∀ t, Trail L v t (mixIndex l) e.groupStart.st → History L (groupSeg e.groupStart w).query t →
      mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    (groupSeg e.groupStart w).Assigned L (Machine.schedule (demands (r.issue i))) (9+(tree k).draws)
      (e.event k l (BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList) W) := by
  let seg := groupSeg e.groupStart w
  have cap := early_group_cap run
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k+8)
  obtain ⟨t,hist,tr⟩ := g.trail_for (by omega) ver buf cap
  change History L seg.query t at hist
  let T := BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList
  have ready := input _ tr hist
  refine History.fields (n := 0) (s := seg) hist clean (r.issue i)
    _ _ (by
      obtain ⟨_,auth⟩ := run.authLink
      obtain ⟨len,buf⟩ := auth_offsets auth
      have file := (auth_run auth run.auth.anchor).2.1
      have sz := (group_ok run.group).1
      have aligned : (tree k).draws * rowBytes (tree k) % 8 = 0 := by fin_cases k <;> decide
      simp only [seg,groupSeg,ByteArray.size_append,ByteArray.size_extract,buf,
        show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray]
      rw [file] at sz ⊢
      split
      · change 32 + (0 + _) ≠ _ ∧ 32 + (0 + _) ≠ _
        omega
      · rw [ByteArray.size_extract]
        omega) (run.price l T W) ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  have result := tr.earlyPolyAt clean late seed run.auth a b entry cut (coordinates u l) eq hp
  rw [r.hit i (.mix l) _ _ _ tr.len]
  change (r.mix l pre (groupSeg e.groupStart w).query t).run = _
  rw [post,laterMix,ready,result,switchTest_exact run]

end
end Packed674.Machine
