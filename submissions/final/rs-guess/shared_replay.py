"""Generate the shared 271-query history proof using the graded joint dependencies."""
from pathlib import Path
import re
import sys


def generate(deps):
    def source(name):
        return (deps / ('Joint' + name + '.lean')).read_text()

    def body(name):
        return source(name).split('\n',1)[1]

    fold = body('Fold')
    path = body('Path')
    capture = body('Capture').replace('import ColumnCoverage','')
    entry = '''import SharedHistory
import JointLate
import JointPrice
import ColumnCoverage
import ColumnLayers
''' + fold[:fold.index('variable {k : Fin 3}')] + '''
end
end Packed674.Columns14.JointDomain.Seed
end
''' + path[path.index('namespace Packed674.JointBinding'):path.index('theorem trial_node_range')] + '''
end Packed674.Layer
'''
    entry += capture + body('Evidence') + body('Execution').replace(
        'namespace Packed674.Columns14.Trial\n',
        'namespace Packed674.Columns14.Trial\nopen Packed674.Columns14.SharedReader\n')
    replay = body('Replay').replace('JointChain', 'SharedChain').replace('JointPrefix','SharedDense')
    replay = replay.replace('View initialSpans frontSpans', 'initialSpans')
    replay = replay.replace('Buffered read_one read_many restCount payload on_disk', 'restCount payload')
    replay = replay.replace('Front.packedSize', 'SharedLayout.packedSize').replace('Front.schedule', 'SharedLayout.schedule')
    replay = replay.replace('frontSpans', 'SharedLayout.frontSpans').replace('Trial.rows_trace', 'SharedReader.rows_trace')
    replay = replay.replace('Machine.Chain.lengths.1', 'SharedLayout.replay_layout.1')
    replay = replay.replace('unfold schedule at f', 'unfold schedule SharedLayout.replay at f')
    replay = replay.replace("simpa only [Nat.zero_add,Nat.add_zero] using f.left", "simpa only [Nat.zero_add,Nat.add_zero] using! f.left")
    replay = replay.replace('theorem high_seed', '''theorem on_disk (h : View π front v) (a n : Nat) (lo : 5936 ≤ a) (hi : a+n ≤ 16840) :
    piece v (a+1048,n) = π.extract a (a+n) := by
  dsimp only [piece]
  rw [show a+1048+n = a+n+1048 by omega,h.disk _ _ lo (by omega) hi]

theorem high_seed''')
    replay = replay.replace('Input.TrialCaptured pi L e', '∀ k, Captured L (SharedDense.virtual14 pi) (startAt k) (Input.blocks e k)')
    shift = {n:n-1344 for n in (5800,5840,5936,5992,10864,14968,16840)}
    shift.update({n:n-1728 for n in (6984,7040,11912,16016)})
    shift.update({n:n-54 for n in (203,204,221,256,273,308)})
    shift[1048] = 664
    replay = re.sub(r'\b[0-9]+\b',lambda m:str(shift.get(int(m[0]),m[0])),replay)
    accepted = body('Accepted').replace('TrialEntry','SharedEntry')
    for word in ('unpack','verify','unpacked','start_ok','after_seed','opening_trace',
                 'trialOpening14','OpeningTrace'):
        accepted = accepted.replace('Trial.'+word, 'SharedReader.'+word)
    for word in ('expand','logicalSize','packedSize','schedule'):
        accepted = accepted.replace('Front.'+word,'SharedLayout.'+word)
    accepted = accepted.replace('Machine.Chain.virtual_view','SharedChain.virtual_view')
    accepted = accepted.replace('Machine.Chain.virtual ', 'SharedChain.logicalTape ')
    accepted = accepted.replace('Machine.Chain.View','SharedChain.View')
    accepted = accepted.replace('JointChain', 'SharedChain').replace('JointPrefix','SharedDense')
    accepted = accepted.replace('Compact.capture Compact.eval','SharedLayout.capture')
    accepted = accepted.replace('Compact.capture','SharedLayout.capture').replace(' 203 last.st',' 149 last.st')
    accepted = accepted.replace('Input.TrialCaptured pi L e ∧',
        '(∀ k, SharedChain.Captured L (SharedDense.virtual14 pi) (SharedChain.startAt k) (Input.blocks e k)) ∧')
    loaded = Path(__file__).with_name('SharedLoaded.lean.in').read_text()
    accepted = accepted.replace('open Lvm6.V in', loaded + '\nopen Lvm6.V in')
    accepted = accepted.replace('    eq.alphas.toList.length', '    LoadedChallenges c pi L e ∧\n    eq.alphas.toList.length')
    accepted = accepted.replace('replay.captured sameTarget,fastCheck_spec check',
        'replay.captured sameTarget,load_challenges len clean (replay.captured sameTarget),fastCheck_spec check')
    return entry + replay + '\n' + accepted


def bit_variant(text, deps):
    # The bit proof uses its own log relation. It must not inherit the
    # whole-byte canonical label or collision lemmas from JointLate.
    late = (deps / 'JointLate.lean').read_text()
    linked = late[late.index('inductive Linked'):late.index('def canonical (l : Layer)')]
    linked = linked.replace('Columns14.Trial.pair','Columns14.BitPaths.pair')
    text = text.replace('import JointLate\n','')
    text = text.replace('namespace Packed674.JointBinding\nopen RecursionFast\n',
                        'namespace Packed674.BitBinding\nopen RecursionFast\n' + linked)
    text = text.replace('JointBinding','BitBinding').replace('SharedReader','BitReader')
    text = text.replace('Columns14.Trial.header','Columns14.BitPaths.header')
    text = text.replace('open Layer (Live sibling query_inv)', 'open Layer (Live query_inv)')
    text = re.sub(r'\b(sibling|ascend)\b',r'BitPaths.\1',text)
    text = text.replace('by_cases hb : k+w ≤ buf.size <;> simp [BitPaths.sibling,hj,hb] at e',
                        'simp [BitPaths.sibling,hj,guard] at e\n      split at e <;> simp_all')
    text = text.replace('      rw [e.2.1]; exact v', '')
    for name in ('trialOpenRows','trialRows'):
        text = text.replace('Trial.'+name,'BitReader.'+name)
    text = text.replace('BitReader.trialOpenRows_valid','Trial.trialOpenRows_valid')
    text = re.sub(r'(?<![.\w])(trialOpenRows|trialRows)\b',r'BitReader.\1',text)
    return text


if __name__ == '__main__':
    deps = Path(sys.argv[1])
    text = generate(deps)
    if '--bits' in sys.argv[3:]:
        text = bit_variant(text, deps)
    else:
        text = text.replace('import JointLate', 'import SharedLate')
    Path(sys.argv[2]).write_text(text)
