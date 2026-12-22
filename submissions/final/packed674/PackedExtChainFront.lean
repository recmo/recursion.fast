import PackedExtChainRoute
import PackedExtChainView
import PackedDrive

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}

structure Buffered (v : Proof) (s : NS) (o b : Nat) : Prop where
  offset : o = s.off+136
  start : 840 ≤ s.off
  bound : s.off ≤ 7256
  len : b ≤ o
  buf : s.buf = v.extract (o-b) o

theorem read_one (h : View π front v) (hs : Buffered v s o b) (n : Nat)
    (run : ((PN front []).rd n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n) (b+n) ∧ t.st = s.st := by
  simp only [PN] at run
  split at run
  · cases run
  next room =>
    obtain ⟨eq,start,bound,len,buf⟩ := hs
    have fit : s.off+n ≤ 7256 := by have := h.hf; omega
    refine ⟨_,run,⟨by dsimp; omega,by dsimp; omega,fit,by omega,?_⟩,rfl⟩
    dsimp only
    rw [buf,← h.body s.off (s.off+n) start (by omega) fit,← eq,
      show s.off+n+136 = o+n by omega,Nat.add_sub_add_right,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]

theorem read_many (h : View π front v) (hs : Buffered v s o b) (n count : Nat)
    (run : ((PN front []).rep ((PN front []).rd n) count s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n*count) (b+n*count) ∧ t.st = s.st := by
  induction count generalizing o b s with
  | zero => exact ⟨s,run,by simpa using hs,rfl⟩
  | succ count ih =>
    let f := (PN front []).rd n
    obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).rep f count t k) h hs n run
    obtain ⟨t,ht,bt,st⟩ := ih bu hu
    refine ⟨t,ht,?_,st.trans su⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc, Nat.add_right_comm o,Nat.add_right_comm b]
    exact bt

theorem draw_one (front : Proof) (hs : Buffered v s o b) (test upd)
    (run : ((PN front []).draw test upd s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧ Route L v [(o-b,b)] s.st t.st := by
  simp only [PN] at run
  split at run
  next ok =>
    rw [OProg.runLog] at run
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at run
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at run
      split at run
      next check =>
        refine ⟨_,run,⟨hs.offset,hs.start,hs.bound,Nat.zero_le _,by simp⟩,Route.one ?_⟩
        have hpiece : piece v (o-b,b) = s.buf := by
          simp only [piece,Nat.sub_add_cancel hs.len,hs.buf]
        rw [hpiece,← eq]
        exact hm
      next => cases run
  next => cases run

theorem draw_rest (front : Proof) (hs : Buffered v s o 0) (n : Nat)
    (run : ((PN front []).rep ((PN front []).draw tt keepPs) n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧
      Route L v (List.replicate n (o,0)) s.st t.st := by
  induction n generalizing s with
  | zero => exact ⟨_,run,hs,Route.empty⟩
  | succ n ih =>
    let f := (PN front []).draw tt keepPs
    obtain ⟨u,hu,bu,ru⟩ := draw_one (k := fun t => (PN front []).rep f n t k) front hs tt keepPs run
    obtain ⟨t,ht,bt,rt⟩ := ih bu hu
    rw [List.replicate_succ]
    exact ⟨t,ht,bt,ru.append rt⟩

theorem drive_route (h : View π front v) (items : List V.Item) (simple : items.all Front.simple)
    (hs : Buffered v s o b) (run : (driveN front [] items s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Route L v (msgsAux [] items o b) s.st t.st := by
  induction items generalizing s o b with
  | nil => exact ⟨s,run,Route.empty⟩
  | cons i items ih =>
    rw [List.all_cons,Bool.and_eq_true] at simple
    obtain ⟨hi,tail⟩ := simple
    let later := fun t => driveN front [] items t k
    cases i with
    | E n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 16 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | K n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 8 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | G g =>
      obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).draw (pw g) keepPs t later) h hs 8 run
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front bu (pw g) keepPs hu
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [Nat.add_sub_add_right,su] at ra
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | B =>
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front hs tt keepPs run
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | D n =>
      cases n with
      | zero => rw [msgsAux]; exact ih tail hs run
      | succ n =>
        let f := (PN front []).draw tt keepPs
        obtain ⟨a,ha,ba,ra⟩ := draw_one (k := fun t => (PN front []).rep f n t later) front hs tt keepPs run
        obtain ⟨u,hu,bu,ru⟩ := draw_rest (k := later) front ba n ha
        obtain ⟨t,ht,rt⟩ := ih tail bu hu
        rw [msgsAux]
        exact ⟨t,ht,ra.append (ru.append rt)⟩
    | _ => cases hi

theorem front_route (h : View π front v) {u : Wire.Cursor} {last : NS}
    (pending : u.pending = π.extract 6264 6360)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) :
    Route L v frontSpans u.st last.st := by
  let k := fun t : NS => OProg.ret (decide (t.st = last.st))
  have run := drive k (by simp [k,OProg.runLog])
  have hs : Buffered v (Front.startState u) 976 96 :=
    ⟨rfl,le_rfl,by change 840 ≤ 7256; decide,by decide,pending.trans (h.seed 6264 6360 (by decide)
      (by decide) (by decide)).symm⟩
  obtain ⟨t,ht,rt⟩ := drive_route h _ Front.simple_schedule hs run
  simp [k,OProg.runLog] at ht
  rw [← ht]
  exact rt

end Packed674.Machine.Chain
