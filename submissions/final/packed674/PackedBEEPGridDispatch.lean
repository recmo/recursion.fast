import PackedBEEPGridTest
import PackedBEEPNextMessage
import PackedHistoryPacket

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

def atoms : V.Item → List Nat
  | .E k => List.replicate k 16
  | .K k => List.replicate k 8
  | .G _ => [8,0]
  | .D k => List.replicate k 0
  | .B => [0]
  | _ => []

abbrev Group := List Nat × Nat

def addAtom (w : Nat) (groups : List Group) : List Group :=
  match groups with
  | [] => if w = 0 then [([],0)] else []
  | (rs,n)::gs =>
    if w = 0 then
      if rs.isEmpty then ([],n+1)::gs else ([],0)::groups
    else (w::rs,n)::gs

def groups : List Group := (Front.schedule.flatMap atoms).foldr addAtom []

def reads : List Nat → List UInt8 → List Ev
  | [],_ => []
  | w::ws,xs => .read (eOfBytes (xs.take w)) :: reads ws (xs.drop w)

def parse (test : List Ev → Nat → Test) : List Group → List Ev → Nat → Log → ByteArray → Test
  | [],_,_,_,_ => .skip
  | (rs,n)::gs,h,k,xs,q =>
    let h' := h ++ reads rs ((bl (xs.headD (q,default)).1).drop k)
    if xs.isEmpty then test h' n
    else parse test gs (h' ++ (xs.take (n+1)).map fun p => Ev.sample (chalOf p.2)) 32 (xs.drop (n+1)) q

def choose (x : Hdr) (s : Stack) : List Ev → Nat → Test :=
  if hs : PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc then
    if low : IsLowB s then sampleTest (gridSpec x s low hs) else fun _ _ => .skip
  else fun _ _ => .skip

def header (t : Log) : Hdr :=
  hdrView P17B (bl ((queryAt t 1).extract 32 872))

def selected (u : Assignment keys) (pre t : Log) (q : ByteArray) : Stack :=
  stackOf (stackPacked (messageAt 0 (coordinates u 0) pre ((q,default)::t)))

def dispatch (u : Assignment keys) : Dispatch := fun pre q t =>
  parse (choose (header t) (selected u pre t q)) groups [] 128 (t.reverse.drop 32) q

end
end Packed674.BEEP.Grid
