import UnifiedEndpoints

namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- An endpoint word is a stack read, a public constant or the sum of two
    such words when a Keccak row continues a previous block. -/
inductive Read where
  | tap (i : Nat)
  | const (a : K)
  | add (a b : Read)

def Read.eval (q : Stack) : Read → K
  | .tap i => unpackStack32 q i
  | .const a => a
  | .add a b => a.eval q + b.eval q

def Read.ok : Read → Prop
  | .tap i => i < 2^20
  | .const _ => True
  | .add a b => a.ok ∧ b.ok

def Read.limb (q : Stack) (c : Nat) : Read → K
  | .tap i => q (2*i+c)
  | .const a => packStack32 (fun _ => a) c
  | .add a b => a.limb q c + b.limb q c

theorem Read.combine (q : Stack) (r : Read) :
    r.limb q 0 + g * r.limb q 1 = r.eval q := by
  induction r with
  | tap i => rfl
  | const a => exact unpack_packStack32 (fun _ => a) 0
  | add a b ha hb =>
    simp only [limb, eval, mul_add, ← ha, ← hb]
    ac_rfl

theorem Read.low {q : Stack} (hq : ∀ i < 2^21, q i ∈ Subfield32.low)
    {c : Nat} (hc : c < 2) {r : Read} (hr : r.ok) : r.limb q c ∈ Subfield32.low := by
  induction r with
  | tap i =>
    change i < 2^20 at hr
    exact hq _ (by omega)
  | const a => exact packStack32_mem_low (fun _ => a) c
  | add a b ha hb =>
    change a.ok ∧ b.ok at hr
    exact Subfield32.low.add_mem (ha hr.1) (hb hr.2)

def messageRead (x l : Nat) : Read :=
  if x < 2052 then
    let i := 17*x+l
    if i < 34875 then .tap (streamBase+i)
    else if i < 34884 then .const (K.ofLane (Lvm.QLink.padLane 279000 i).toUInt64)
    else .const 0
  else if x < 2501 then .tap (xAddr (x-2052) l)
  else .const 0

def readAt (top : Bool) (i : Nat) : Read :=
  let x := i%4096
  let l := i/4096
  if top then .tap (l*rows + physical x)
  else if l < 25 then
    .add (if cont x then .tap (yAddr (physical (x-1)) l) else .const 0)
      (if l < 17 then messageRead x l else .const 0)
  else .tap ((l-25)*rows + physical x)

theorem message_eval (q : Stack) (x l : Nat) :
    (messageRead x l).eval q = msg q x l := by
  unfold messageRead msg stream
  dsimp only
  split_ifs <;> rfl

theorem read_eval (top : Bool) (q : Stack) (i : Nat) :
    (readAt top i).eval q = endpoint top q i := by
  simp only [readAt, endpoint, column, input, output]
  split_ifs <;> simp only [Read.eval, message_eval]

theorem read_ok (top : Bool) {i : Nat} (hi : i < 2^20) : (readAt top i).ok := by
  have hm : ∀ x l : Nat, l < 17 → (messageRead x l).ok := by
    intro x l hl
    unfold messageRead
    dsimp only
    split_ifs <;> simp only [Read.ok, xAddr, xBase, streamBase] <;> omega
  unfold readAt
  dsimp only
  split_ifs <;> simp only [Read.ok, physical, rows, yAddr, states] <;>
    (try apply And.intro) <;> first | trivial | exact hm _ _ (by omega) | omega

def virtualStack (top : Bool) (q : Stack) (i : Nat) :=
  (readAt top (i/2)).limb q (i%2)

theorem unpack_virtual (top : Bool) (q : Stack) :
    unpackStack32 (virtualStack top q) = endpoint top q := by
  funext w
  simp only [unpackStack32, virtualStack, show 2*w/2 = w by omega,
    show (2*w+1)/2 = w by omega, show 2*w%2 = 0 by omega, show (2*w+1)%2 = 1 by omega,
    Read.combine, read_eval]

end Packed674.Unified.Terminal.Placement
