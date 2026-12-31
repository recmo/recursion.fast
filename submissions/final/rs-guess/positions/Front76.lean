import Initial76

namespace Trial.Entry.Front
open RecursionFast Lvm
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

-- The first eight front nonces retain their full widths even in the
-- shortened wire. The final five bits spill into the front trailer.
def stream (w : Proof) :=
  number (w.extract 1 7 ++ w.extract (Initial.frontEnd-80) (Initial.frontEnd-79))

def payload (bits : Nat) (ys : ByteArray) (i : Nat) : ByteArray :=
  if i = 0 then ys ++ bytes 8 (bits % 2048)
  else if i < 27 then .empty
  else bytes 8 ((bits >>> (11 + (i-27)*6)) % 64)

def valid (i : Nat) (d : Digest) : Bool :=
  let v := Packed674.Layer.little (digestBytes d) 16 8
  if i = 0 then decide (v < 2^58)
  else if i < 27 then true
  else decide (v < 2^63) && (i != 32 || Packed674.readE (digestBytes d) 0 != 0)

structure Point where
  state : Digest
  values : Array FE2

def step (s : Point) (d : Digest) : Point :=
  ⟨d,s.values.push (Packed674.readE (digestBytes d) 0)⟩

def walk (bits : Nat) (ys : ByteArray) : Nat → Point → OProg (Option Point)
  | 0, s => .ret (some s)
  | n+1, s =>
    .query (digestBytes s.state ++ payload bits ys s.values.size) fun d =>
      if valid s.values.size d then walk bits ys n (step s d) else .ret none

def block (w : Proof) (s : Initial.Data) :=
  walk (stream w) s.pending 34 ⟨s.state,#[]⟩

abbrev Tail := Digest → Digest → Proof → Array Nat → Array Nat → Initial.Data → Point → OProg Bool

def after (k : Tail) : Initial.Tail := fun vk c w a b s =>
  (block w s).bind fun
    | none => .ret false
    | some t => k vk c w a b s t

def reader (k : Tail) := Initial.reader (after k)

def recover (c : Digest) (pi : Proof) (L : Log) : Option (PrefixData × Initial.Data × Point) := do
  let (p,s) ← Initial.recover c pi L
  let some t ← (block (pi.extract 0 (pi.size-59)) s).runLog L | none
  return (p,s,t)

theorem walk_length {bits : Nat} {ys : ByteArray} {L : Log} {t : Point}
    (n : Nat) (s : Point) (ok : (walk bits ys n s).runLog L = some (some t)) :
    t.values.size = s.values.size + n := by
  induction n generalizing s with
  | zero =>
    simp [walk,OProg.runLog] at ok
    subst t
    simp
  | succ n ih =>
    rw [walk,OProg.runLog] at ok
    cases e : L.find? (fun p => decide
      (p.1 = digestBytes s.state ++ payload bits ys s.values.size)) with
    | none => simp [e] at ok
    | some p =>
      rw [e] at ok
      simp only [Option.bind_some] at ok
      by_cases good : valid s.values.size p.2 = true
      · simp [good] at ok
        have h := ih (step s p.2) ok
        simp [step] at h
        omega
      · simp [good,OProg.runLog] at ok

theorem recover_complete {k : Tail} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader k) vk c pi).runLog L = some true) :
    ∃ p s t, recover c pi L = some (p,s,t) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      t.values.size = 34 ∧
      (k vk c (pi.extract 0 (pi.size-59)) p.left p.right s t).runLog L = some true := by
  obtain ⟨p,s,hp,ha,hb,h⟩ := Initial.recover_complete ok
  rw [after,Lvm6.CompactB.OProg.runLog_bind] at h
  cases e : (block (pi.extract 0 (pi.size-59)) s).runLog L with
  | none => simp [e] at h
  | some v =>
    cases v with
    | none => simp [e,OProg.runLog] at h
    | some t =>
      have len := walk_length (bits := stream (pi.extract 0 (pi.size-59))) (ys := s.pending)
        34 ⟨s.state,#[]⟩ e
      exact ⟨p,s,t,by simp [recover,hp,e],ha,hb,len,by simpa [e] using h⟩

end Trial.Entry.Front
