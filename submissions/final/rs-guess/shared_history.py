"""Rebase the fixed replay window and trace lemmas on the 4,456-byte front."""
from pathlib import Path
import sys

LEAN = Path(__file__).resolve().parents[1] / 'lean'


def generate(deps):
    view = (LEAN / 'PackedBundle0341.lean').read_text()
    view = view[view.index('section ScopePackedExtChainView'):view.index('theorem draw_one')]
    view = view.replace('Packed674.Machine.Chain', 'Packed674.Columns14.SharedChain')
    view = view.replace('theorem virtual_view', '''theorem virtualPrefix_size {π front : Proof} (hp : 16840 ≤ π.size) (hf : front.size = 6848) :
    (SharedPrefix.virtualPrefix π front).size = 16160 := by
  simp only [SharedPrefix.virtualPrefix,ByteArray.size_append,ByteArray.size_extract]; omega

theorem virtual_size {π front : Proof} (hp : 17888 ≤ π.size) (hf : front.size = 6848) :
    (logicalTape π front).size = π.size := by
  rw [logicalTape,padded,ByteArray.size_append,ByteArray.size_append,virtualPrefix_size (by omega) hf,
    ByteArray.size_extract]
  change 16160 + 1728 + _ = _
  omega

theorem virtual_view''')
    a = view.index('  let r := π.extract')
    b = view.index('  have ha', a)
    view = view[:a] + view[b:]
    a = view.index('  have hd : (a ++ b')
    b = view.index('  refine ⟨hp,hf', a)
    view = view[:a]+'''  have hd : (a ++ b ++ c ++ d).size = 16160 := virtualPrefix_size (by omega) hf
  have reduce (i j : Nat) (h : j ≤ 16160) :
      (logicalTape π front).extract i j = (a ++ b ++ c ++ d).extract i j := by
    have pad : (padded π front).size = 17888 := by
      rw [padded,ByteArray.size_append,virtualPrefix_size (by omega) hf]
      rfl
    rw [logicalTape,ByteArray.extract_append_left_exact _ _ _ _ (by omega),padded]
    exact ByteArray.extract_append_left_exact (a ++ b ++ c ++ d) _ _ _ (by omega)
''' +view[b:]
    view = view.replace('(virtual π front)', '(logicalTape π front)')
    view += 'end Packed674.Columns14.SharedChain\nend ScopePackedExtChainFront\n'
    history = (deps / 'JointHistory.lean').read_text().replace('import JointExecution', '')
    capture = (deps / 'JointCapture.lean').read_text()
    history = history.replace('theorem folds_trace',capture[capture.index('def priceAt'):capture.index('theorem folds_run')] + 'theorem folds_trace')
    history = history.replace('BEEP.TrialProof.price_list', 'price_list')
    history = history.replace('JointChain', 'SharedChain').replace('325-query', '271-query')
    history = history.replace('View initialSpans frontSpans', 'initialSpans')
    history = history.replace('Buffered read_one read_many restCount payload on_disk', 'restCount payload')
    history = history.replace('Front.schedule', 'SharedLayout.schedule').replace('Front.simple_schedule', 'SharedLayout.simple_schedule')
    history = history.replace('Route L v frontSpans', 'Route L v SharedLayout.frontSpans')
    src = 'import SharedAcceptance\n' + view + history
    for old,new in [(6848,5120),(5800,4456),(5840,4496),(5936,4592),(16840,15496),
                    (4960,3616),(6984,5256),(1048,664)]:
        src = src.replace(str(old),str(new))
    return src+'\n#print axioms Packed674.Columns14.SharedChain.front_route\n'


if __name__ == '__main__':
    Path(sys.argv[2]).write_text(generate(Path(sys.argv[1])))
