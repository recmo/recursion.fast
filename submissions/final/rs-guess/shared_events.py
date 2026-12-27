"""Use the shared sumcheck grid for event selection, replay and row recovery."""
from pathlib import Path
import re
import sys


MODULES = ('Events', 'Quota', 'Post', 'Later', 'Switch', 'Grid')


def grid(src):
    src = src.replace('Front.schedule', 'SharedLayout.schedule').replace(
        'Front.simple_schedule', 'SharedLayout.simple_schedule')
    src = src.replace('Compact.capture Compact.eval', 'SharedLayout.capture')
    a = src.index('  have fast : Packed674.')
    b = src.index('  rw [fast] at rel', a)
    src = src[:a] + '''  have fast : Packed674.Shared.gridFast x raw tr = some (r.claim x,[]) := by
    rw [← Packed674.Shared.captured,VF.bind,cap]
    rfl
  have rel := Packed674.Shared.gridTwin x flag checked raw tr
''' + src[b:]
    src = src.replace('  have rel := Packed674.Shared.gridTwin x flag checked raw tr',
                      '  have twin : TwinF FClaim.dec (sharedProgram x) (Packed674.Shared.gridFast x) :=\n'
                      '    Packed674.Shared.gridTwin x flag checked\n  have rel := twin raw tr')
    for old,new in (('groups','sharedGroups'),('grouped','sharedGrouped'),('gridSpec','sharedSpec'),
                    ('frontProgram','sharedProgram')):
        src = re.sub(r'\b'+old+r'\b',new,src)
    return src.replace('BEEP.Grid.draws','BEEP.Grid.sharedDraws').replace(
        'BEEP.Grid.finish','BEEP.Grid.sharedFinish').replace('Transcript.rootAt','SharedChain.rootAt')


def stage(deps, out):
    for name in MODULES:
        src = (deps / f'Joint{name}.lean').read_text()
        for dep in ('FrontData', *MODULES):
            src = src.replace('import Joint' + dep + '\n', 'import Shared' + dep + '\n')
        src = src.replace('JointChain', 'SharedChain').replace('piece View queryAt', 'piece queryAt')
        src = src.replace('Trial.rows_trace', 'SharedReader.rows_trace')
        src = src.replace('BEEP.Grid.choose', 'BEEP.Grid.sharedChoose').replace(
            'BEEP.Grid.groups', 'BEEP.Grid.sharedGroups')
        offsets = {203:149,5840:4496,5936:4592,16840:15496,1048:664}
        src = re.sub(r'\b[0-9]+\b', lambda m: str(offsets.get(int(m[0]),m[0])), src)
        if name == 'Events':
            src = 'import SharedTests\n' + src
            src = src.replace('open Transcript (firstLoss firstPrice highAt fourAt rootAt)',
                '''open Transcript (firstLoss firstPrice)
open SharedChain (highAt rootAt)
def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (JointDomain.blockAt k + 17)) (samplesAt t (JointDomain.seedAt k)).toList''')
        if name == 'Later':
            src = src.replace('open Transcript (fourAt highAt)', 'open JointDomain.Replay (fourAt)')
            src = src.replace('Transcript.fourAt', 'JointDomain.Replay.fourAt')
            src = src.replace('show Policy.blockAt k = JointDomain.blockAt k from rfl,show Policy.seedAt k = JointDomain.seedAt k from rfl,','')
        if name in ('Later', 'Switch'):
            src = re.sub(r'  have high : Transcript.highAt t l = e.high := by.*?exact high\n', '', src, flags=re.S)
        if name == 'Grid':
            src = grid(src)
            name = 'GridProof'
        (out / f'Shared{name}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
