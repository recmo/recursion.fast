import PackedHistoryPacket

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def firstTest (T : Tup E2 4) (q : ByteArray) (cl : FClaim) :=
  Test.fields 4 (mixLoss T (frontWord cl) cl.v.toE2 (q.extract 32 80))
    (mixLoss_price T (frontWord cl) cl.v.toE2 _)

def firstMix (msg : Log → Log → Tup E2 4) : Dispatch := fun pre q t =>
  if h : ∃ cl, Chain.FrontData t 213 cl then firstTest (msg pre t) q h.choose else Test.skip

namespace Packet
variable {a : Packet} {L : Log} {π : Proof}

theorem target_separate {v : Proof} (hv : 19288 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    (Chain.target v p s).size ≠ 69 ∧ (Chain.target v p s).size ≠ 261 := by
  obtain ⟨_,div,cap⟩ := Chain.span_valid p
  rw [Chain.target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,Chain.piece,ByteArray.size_extract]
  omega

theorem Valid.mix_query (h : a.Valid L π) :
    let q := (groupSeg a.exec.u a.exec.v).query
    q = Chain.target (a.tape π) 213 a.last.st ∧ q.extract 32 80 = a.exec.answers := by
  obtain ⟨_,fp,kp,_⟩ := Wire.seed_run h.seed h.anchored
  change a.u.k = 6360 at kp
  change a.u.pi = π at fp
  obtain ⟨_,content,_,hu⟩ := Wire.take_ok h.run.answers
  have empty : a.last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have head : (groupSeg a.exec.u a.exec.v).query =
      digestBytes a.last.st ++ π.extract 6360 6416 := by
    simp only [groupSeg,hu,content,empty,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6360 ≤ 6360+48),
      Nat.max_eq_right (by decide : 6360+48 ≤ 6360+48+8)]
  dsimp only
  rw [head]
  constructor
  · rw [Chain.target,ite_eq_right (by decide),Chain.schedule_fit.mix]
    exact congrArg (digestBytes a.last.st ++ ·) (Chain.on_disk h.view 6360 56 (by decide) (by decide)).symm
  · have size : (digestBytes a.last.st).size = 32 := a.last.st.size_toArray
    rw [ByteArray.extract_append_right_exact _ _ _ _ size.le,size,ByteArray.extract_extract,content]
    simp only [kp,fp]; rfl

attribute [local irreducible] mixLoss frontWord groupSeg Chain.target Routing.issue
theorem first_post {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    {msg : Log → Log → Tup E2 4} (route : r.mix 0 = firstMix msg)
    {t pre : Log} {q : ByteArray} {cl : FClaim} {T : Tup E2 4} {v : ByteArray}
    (len : t.length = 213) (data : Chain.FrontData t 213 cl)
    (e : msg pre t = T) (eq : q.extract 32 80 = v) :
    r.issue i pre q t = Test.fields 4 (mixLoss T (frontWord cl) cl.v.toE2 v)
      (mixLoss_price T (frontWord cl) cl.v.toE2 v) := by
  subst v T
  have ex : ∃ c, Chain.FrontData t 213 c := ⟨cl,data⟩
  have slot : t.length = (Charge.mix 0).index := len.trans (by decide)
  exact (r.hit i (.mix 0) pre q t slot).trans (by
    change r.mix 0 pre q t = _
    rw [route,firstMix,dite_eq_left ex,ex.choose_spec.unique data le_rfl]
    rfl)

theorem Valid.first_assigned (h : a.Valid L π)
    {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    (msg : Log → Log → Tup E2 4) (route : r.mix 0 = firstMix msg) (T : Tup E2 4)
    (chosen : ∀ pre tail t, L = pre ++ tail → History pre (groupSeg a.exec.u a.exec.v).query t →
      Chain.Trail L (a.tape π) t 213 a.last.st → msg pre t = T) :
    (groupSeg a.exec.u a.exec.v).Assigned L (Machine.schedule (demands (r.issue i))) 4
      (mixLoss T (frontWord a.cl) a.cl.v.toE2 a.exec.answers) := by
  obtain ⟨t,hist,tr⟩ := h.atMix.trail h.ver
  rw [← h.mix_query.1] at hist
  have data := h.frontData tr hist
  refine History.fields (n := 0) (s := groupSeg a.exec.u a.exec.v) hist h.clean (r.issue i)
    4 _ (by rw [h.mix_query.1]; exact target_separate (h.view.size.symm ▸ h.view.hp) (by decide) _)
    (mixLoss_price T (frontWord a.cl) a.cl.v.toE2 a.exec.answers) ?_
  intro pre tail eq
  let seg := groupSeg a.exec.u a.exec.v
  have e := chosen pre ([(seg.query,seg.draw 0)] ++ tail) t
    (by rw [← List.append_assoc]; exact eq) (hist.prefix h.clean eq) tr
  exact congrArg Test.run (first_post r i route tr.len data e h.mix_query.2)

end Packet
end
end Packed674.Machine
