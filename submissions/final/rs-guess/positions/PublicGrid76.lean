import PublicView76

namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Machine.Chain (Span piece draws)
open _root_.Trial.Entry _root_.Trial.Entry.Public
open BEEP.Grid (atoms pushRead pushDraw)
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 20000

def spans : List Nat → Nat → Nat → List Span
  | [],_,_ => []
  | w::ws,o,b => if w = 0 then (o-b,b) :: spans ws o 0 else spans ws (o+w) (b+w)

def grid := msgsAux [] Internal.schedule 256 112
theorem grid_spans : spans (Internal.schedule.flatMap atoms) 256 112 = grid ∧
    grid.length = 120 := by decide +kernel


variable {L : Log} {π front v : Proof} {s z : NS} {o b : Nat}

theorem route_grid (h : View π front v) {ws : List Nat} (tr : BEEP.Grid.Trace L front s z ws)
    (hs : SharedChain.Buffered v s o b) : Route L v (spans ws o b) s.st z.st := by
  induction tr generalizing o b with
  | nil => exact Route.empty
  | @rd s z w ws nz bound _ ih =>
    rw [spans,ite_eq_right nz]
    apply ih
    obtain ⟨eq,start,_,len,buf⟩ := hs
    have fit : s.off+w ≤ 4552 := by have := h.hf; omega
    refine ⟨by dsimp [pushRead]; omega,by dsimp [pushRead]; omega,fit,by omega,?_⟩
    dsimp only [pushRead]
    rw [buf,← h.body s.off (s.off+w) start (by omega) fit,← eq,
      show s.off+w+136 = o+w by omega,Nat.add_sub_add_right,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
  | @draw s z d ws cap mem _ ih =>
    rw [spans,ite_eq_left rfl]
    obtain ⟨eq,start,bound,len,buf⟩ := hs
    have e : BEEP.Grid.query s = digestBytes s.st ++ piece v (o-b,b) := by
      simp only [BEEP.Grid.query,piece,Nat.sub_add_cancel len,buf]
    rw [e] at mem
    exact Route.cons mem (ih ⟨eq,start,bound,by omega,by simp [pushDraw]⟩)

theorem at_two {c : Digest} {pi : Proof} {p : PrefixData}
    (hp : recoverPrefix true c pi L = some p)
    (un : (L.map Prod.fst).Nodup) (he : piece v (16192,192) = header c pi p) :
    At L v 2 p.state := by
  unfold recoverPrefix at hp
  simp only [bind,Option.bind_eq_some_iff] at hp
  obtain ⟨_,_,x,_,y,_,d,hd,s,hs,eq⟩ := hp
  cases eq
  apply at_header un (Opening.Trace.Route.first_mem hd) _ (by decide +kernel)
  rw [he]
  exact Opening.Trace.Route.first_mem hs

theorem draw_route {w : Proof} {s : Initial.Data} {a : Digest} {acc : Array Digest} {n : Nat}
    (run : (Initial.draws w n acc a).runLog L = some s) :
    Route L v (List.replicate n (144,0)) a s.state ∧ s.pending = Initial.targets w := by
  induction n generalizing a acc with
  | zero =>
    rw [Initial.draws,OProg.runLog] at run
    rw [← Option.some.inj run]
    exact ⟨Route.empty,rfl⟩
  | succ n ih =>
    rw [Initial.draws] at run
    obtain ⟨b,mem,h⟩ := Layer.query_inv run
    obtain ⟨r,p⟩ := ih h
    rw [List.replicate_succ]
    exact ⟨(Route.blank 144 mem).append r,p⟩

theorem seed_grid {w : Proof} {s : Initial.Data} {p : Digest}
    (run : (Initial.block w p).runLog L = some (some s))
    (q : piece v (104,40) = Initial.root w ++ _root_.Trial.bytes 8 (Initial.nonce w)) :
    Route L v (draws 104 40 34) p s.state ∧ s.pending = Initial.targets w := by
  unfold Initial.block at run
  split at run
  · cases run
  obtain ⟨d,mem,h⟩ := Layer.query_inv run
  split at h
  · rw [Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at h
    obtain ⟨r,raw,same⟩ := h
    change some (some r) = some (some s) at same
    cases same
    obtain ⟨route,pend⟩ := draw_route (v := v) raw
    exact ⟨Route.cons (by rw [q,← ByteArray.append_assoc]; exact mem) route,pend⟩
  · cases h

end Packed674.Columns14.PublicChain
