import UnifiedMachine
import JointXCost
import Matrix

-- Cost screen only. Keep the existing front, expansion and output as
-- charges, replacing the two descent groups. No execution or address claim.
namespace Trial.Fuel
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc Packed674.Unified.Machine
set_option autoImplicit false
set_option maxRecDepth 100000

def grp (h B cols tb d r : Nat) : GroupX :=
  ⟨sbIR (h+1) h B cols (2^h) d (tb+16) (2^r),
   ldF tb B h, r, 2*2^r, d+3⟩

def groups (h B cols tb d : Nat) (rs : List Nat) : List GroupX :=
  (rs.foldl (fun (t,xs) n =>
    (t+n, xs ++ [{ grp h B cols tb d (t+n) with nr := n }])) (0,[])).2

def tune (l h r : Nat) (gs hs : List Nat) : XIR :=
  let high : LevelX :=
    ⟨trF (15-r) r FDep4.s columns1 (2^h) h buffer1 (FDep4.ch 1) tables1 (tables1+16),
     groups h scratch1 columns1 tables1 (2^(15-r)+r-1) hs,scratch1,columns1,2^h⟩
  let low : LevelX :=
    ⟨.seq (glueIR (15-r) r 7 columns1 (2^h) (FDep4.hi 0) columns (2^l))
      (.seq Packed674.Unified.Machine.expand (trIR l 0 7 buffer (FDep4.ch 0) tables (tables+16))),
     groups l scratch columns tables 32774 gs,scratch,columns,2^l⟩
  .seq front (.seq (.seq (levelX4 h high) (levelX4 l low)) output)

def estimate (h : Nat) (gs : List Nat) := tune 22 h 6 gs [6]

def measureCost (label : String) (p : XIR) : IO Unit := do
  let b := Packed674.JointInner.View.limit p
  IO.println s!"{label} {sizeIR p} {b.fixed} {b.slope} {b.valid}"

#eval measureCost "master" decoder
#eval show IO Unit from do
  for h in [18,19,20,21] do
    for g in [3,4,5] do
      measureCost s!"{h}/{g}" (estimate h [g,7-g])
#eval show IO Unit from do
  for (l,h,r) in [(22,20,6),(22,22,5),(23,22,6),(24,22,6),(24,24,5),(26,26,6),(26,26,5),(22,20,7),(22,22,6),(23,20,6)] do
    for hs in [[r],[3,r-3]] do
      measureCost s!"{l}/{h}/7/{r}/{hs}" (tune l h r [4,3] hs)
end Trial.Fuel
