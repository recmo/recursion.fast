"""Specialize the graded root, coverage and recovery proofs to the shared layout."""
from pathlib import Path
import re
import sys


MODULES = ('Roots','Posted','Bytes','Visible','Freeze','Hits','Bind','Coverage','Certified')


def stage(deps, out):
    for name in MODULES:
        src = (deps / f'Joint{name}.lean').read_text()
        src = src.replace('import JointGrid\n','import SharedGridProof\n')
        for dep in MODULES:
            src = src.replace('import Joint' + dep + '\n', 'import Shared' + dep + '\n')
        src = src.replace('JointChain', 'SharedChain').replace('piece View queryAt', 'piece queryAt')
        src = src.replace('TrialEntry', 'SharedEntry').replace('Machine.Chain.virtual logical', 'SharedChain.logicalTape logical')
        src = src.replace('Front.packedSize', 'SharedLayout.packedSize').replace('Front.expand', 'SharedLayout.expand')
        src = src.replace('Trial.unpack Trial.verify', 'SharedReader.unpack SharedReader.verify')
        offsets = {5800:4456,5936:4592,6808:5464,11680:10336,5992:4648,10864:9520,14968:13624}
        if name in ('Roots','Posted','Bind'):
            offsets.update({a:a-54 for a in (203,204,255,256,307,308,325)})
        src = re.sub(r'\b[0-9]+\b', lambda m: str(offsets.get(int(m[0]),m[0])), src)
        src = src.replace(':= source_tail ', ':= SharedReader.source_tail ')
        if name == 'Bind':
            src = src.replace('    rw [dh.len]\n    fin_cases k <;> rfl', '    rfl')
        if name == 'Coverage':
            src = src.replace('  have er : Transcript.rootAt (drawPast k t) k = rootAt (drawPast k t) k := rfl\n  rw [er,hf,hr,hc,hp]', '  rw [hf,hr,hc,hp]')
        if name == 'Certified':
            prefix = (Path(__file__).resolve().parents[1] / 'lean/PackedBundle0348.lean').read_text()
            a = prefix.index('theorem View.version')
            b = prefix.index('attribute [local irreducible] span', a)
            src = src.replace('theorem Start.last_equations', prefix[a:b] + 'theorem Start.last_equations')
            src = src.replace('stop,history,inputs,_,_,check', 'stop,history,inputs,_,_,_,check')
        (out / f'Shared{name}.lean').write_text(src)


if __name__ == '__main__':
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
