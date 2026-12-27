"""Reconstruct the shared front and samples from the 271-query history."""
from pathlib import Path
import re
import sys


def stage(deps, out):
    for name in ('Trail', 'FrontData'):
        src = (deps / f'Joint{name}.lean').read_text()
        src = src.replace('import JointAccepted', 'import SharedExceptions').replace(
            'import JointTrail', 'import SharedTrail')
        src = src.replace('JointChain', 'SharedChain').replace('piece View queryAt', 'piece queryAt')
        src = src.replace('Front.packedSize', 'SharedLayout.packedSize').replace(
            'Front.schedule', 'SharedLayout.schedule').replace(
            'Compact.capture Compact.eval', 'SharedLayout.capture')
        offsets = {a: a-1344 for a in (5800,5840,5936,6912,7008,11784,11880)}
        offsets.update({a: a-1728 for a in (6848,6984,7960,12832)})
        offsets.update({203:149,204:150,325:271})
        src = re.sub(r'\b[0-9]+\b', lambda m: str(offsets.get(int(m[0]),m[0])), src)
        if name == 'FrontData':
            src = re.sub(r",\s+Nat.min_eq_left \(by decide : 4456 ≤ 4456\+32\),Nat.max_eq_right \(by decide : 4456\+32 ≤ 4456\+40\)", "", src)
            src = src.replace('Front.drive_replay', 'SharedLayout.drive_replay')
            src = src.replace('/-! ## FrontData', DRIVE + '/-! ## FrontData')
        (out / f'Shared{name}.lean').write_text(src)


DRIVE = '''
namespace Packed674.Columns14.SharedLayout
open Packed674.Machine Lvm.FS Packed674.Front
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
variable {L : Log} (π : ByteArray)
open scoped Classical
theorem drive_replay {R : Log} {q : ByteArray} (hist : History L q R) (clean : ¬FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool, (driveN π [] schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v,hv,hr⟩ := walk_replays π schedule simple_schedule s k (drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen
end Packed674.Columns14.SharedLayout

'''


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
