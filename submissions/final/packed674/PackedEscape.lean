import PackedDrawPrice

namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

theorem escape {p : Plan} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {l : Layer} {ps : List Nat} (S : Finset Nat) (ne : pre ≠ [])
    (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (live : (book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false)
    (runDraw : (l.draw state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
      = some (some (ps,last)))
    (selected : p.issue pre (digestBytes state ++ nonce) = draw l (inside S)) :
    ∃ j ∈ ps, j ∉ S := by
  have good := safe ne live
  rw [selected,draw_run _ clean rfl runDraw,hit] at good
  by_contra! h
  exact of_decide_eq_false good h

theorem checked_escape {p : Plan} {L : Log} {root : Digest} {l : Layer} {cs poly}
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (h : Wire.Checked L l root cs poly) :
    ∃ pre q a tail ps u rows, L = (pre ++ [(q,a)]) ++ tail ∧ Chain L q ∧
      ps.length = l.draws ∧ Wire.Evidence l root L cs poly ps u #[] rows ∧
      ∀ S : Finset Nat, pre ≠ [] → p.issue pre q = draw l (inside S) →
        ∃ j ∈ ps, j ∉ S := by
  obtain ⟨d,nonce,ps,last,u,rows,anchor,hd,len,ev⟩ := h.samples
  have mem : ∃ a, (digestBytes d ++ nonce,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    · obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨a,ma⟩
    · cases hd
  obtain ⟨a,ma⟩ := mem
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ma
  rw [show (digestBytes d ++ nonce,a)::tail = [(digestBytes d ++ nonce,a)] ++ tail from rfl,
    ← List.append_assoc] at eq
  subst L
  exact ⟨pre,_,a,tail,ps,u,rows,rfl,anchor.extend _,len,ev,fun S ne => escape S ne clean live hd⟩

theorem pair_avoided {p : Plan} {pre tail : Log} {q : ByteArray} {a b : Digest}
    {price : Nat} {bad : Finset (E2 × E2)} (ne : pre ≠ [])
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (live : (book p ((pre ++ [(q,a)]) ++ tail)).failed = false)
    (seen : (digestBytes a ++ ByteArray.empty,b) ∈ (pre ++ [(q,a)]) ++ tail)
    (paid : Wire.ticket a < Wire.fee price)
    (selected : p.issue pre q = pair price bad) :
    (Wire.fieldOf a,Wire.fieldOf b) ∉ bad := by
  have good := safe ne live
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem (answer_later clean seen)
  have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
    Classical.byContradiction fun e => clean (.inl e)
  rw [List.map_append,List.nodup_append] at unique
  rw [selected,pair,run_answer _ _ _ _ _ unique.2.1,run_done,hit] at good
  intro hit'
  exact of_decide_eq_false good (by simp [Wire.pairCharge,paid,hit'])

theorem certificate_of_plan (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 622408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 250000000000000 + 309*t)
    (plan : Digest → Plan)
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (book (plan vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_ledger setup finish hs ho hf hout hz hc (fun vk => book (plan vk))
    (fun vk => accounted (plan vk)) recover

end
end Packed674.Machine.Future
