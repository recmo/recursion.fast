import PublicGrid76
import PublicBridge76

namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine.Chain (Span piece draws four bridge)
open _root_.Trial.Entry _root_.Trial.Entry.Public Packed674.Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

structure ScheduleFit : Prop where
  seed : Fits 2 (draws 104 40 34)
  front : Fits 37 grid
  mix : span 157 = (4688,56)
  first : Fits 158 (firstBlock 4744)
  left : Fits 173 (bridge 5592 2 3584)
  middle : Fits 208 (four 9392)
  right : Fits 225 (bridge 10208 2 2816)
  last : Fits 260 (four 13240)

theorem schedule_fit : ScheduleFit := by
  have f := fits_all
  unfold schedule at f
  have body : Fits 37 grid := f.left.left.left.left.left.left.right
  have a := f.left.left.left.left.left.right
  have b := f.left.left.left.left.right
  have d := f.left.left.left.right
  have e := f.left.left.right
  have g := f.left.right
  have k := f.right
  have x : (msgsAux [] Internal.schedule 256 112).length = 120 := grid_spans.2
  simp only [List.length_append,x,Nat.zero_add] at a b d e g k
  exact ⟨f.left.left.left.left.left.left.left.right,body,a.head,b,d,e,g,k⟩

variable {L : Log} {vk c : Digest} {pi v : Proof} {d : Record76 L} {t : Checked}

theorem recovered {p : PrefixData} {s : Initial.Data}
    (h : Initial.recover c pi L = some (p,s)) : recoverPrefix true c pi L = some p ∧
    (Initial.block (pi.extract 0 (pi.size-59)) p.state).runLog L = some (some s) := by
  unfold Initial.recover at h
  simp only [bind,Option.bind_eq_some_iff] at h
  obtain ⟨p',hp,s',hs,rest⟩ := h
  cases s' with
  | none => cases rest
  | some s' =>
    change some (p',s') = some (p,s) at rest
    cases rest
    exact ⟨hp,hs⟩

theorem starting (valid : d.Valid t vk c pi)
    (lay : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (tv : Tape c pi d.p v) (uniq : (L.map Prod.fst).Nodup) {g w : Cursor}
    (read : Success L (takeBytes 48) (Opening.initialCursor d.o d.z.st) d.u.answers g)
    (run : Success L (group 4) g d.v.eq.lambda w) :
    View d.o.data d.f v ∧ CursorAt L v d.o.data 158 4072 0 w := by
  obtain ⟨hv,he,q,targets⟩ := view valid lay tv
  obtain ⟨recov,block⟩ := recovered valid.prefixOk
  have beginAt := at_two recov uniq he
  obtain ⟨route,pend⟩ := seed_grid block q
  have buf : SharedChain.Buffered v (Transcript.start d.s) 256 112 :=
    ⟨rfl,le_refl _,by change 120 ≤ 4552; decide,by decide,pend.trans targets.symm⟩
  have gridRoute := route_grid hv valid.grid buf
  rw [grid_spans.1] at gridRoute
  have entered := gridRoute _ schedule_fit.front (route _ schedule_fit.seed beginAt)
  rw [grid_spans.2] at entered
  change At L v 157 d.z.st at entered
  obtain ⟨_,content,_,hu⟩ := take_ok read
  obtain ⟨_,mem,_,_,file,pos,empty⟩ := group_ok run
  have query : (digestBytes d.z.st ++ piece v (4688,56),w.st) ∈ L := by
    rw [hu,content] at mem
    simp only [Opening.initialCursor,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 4016 ≤ 4016+48),
      Nat.max_eq_right (by decide : 4016+48 ≤ 4016+48+8)] at mem
    rw [show piece v (4688,56) = d.o.data.extract 4016 4072 from
      on_disk hv 4016 56 (by decide) (by decide)]
    exact mem
  refine ⟨hv,entered.step schedule_fit.mix query,?_,?_,by simp [empty]⟩
  · rw [file,hu]; rfl
  · rw [pos,hu]; rfl

end Packed674.Columns14.PublicChain
