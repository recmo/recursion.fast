"""Generate the candidate decoder and batch spec from master's generic proofs."""
from pathlib import Path
import re
import sys
here = Path(__file__).resolve().parent
lean = here.parents[1] / 'lean'
out = Path(sys.argv[1])
c = (lean/'UnifiedCandidates.lean').read_text()
c = c.replace('import UnifiedLadder','import Ladder').replace('Packed674.Unified','Trial.Ladder')
c = c[:c.index('  unfold lane')] + '''  unfold lane lane4KContig
  split_ifs <;> rfl

''' + c[c.index('theorem lane_real'):]
c = c.replace('exact card_tupleList_le_jl _ _ _ _ (by decide)', 'refine (card_tupleList_le_jl _ _ _ _ ?_).trans ?_ <;> decide +kernel')
c = re.sub(r'\b(14|8|265000)\b',lambda m:{'14':'15','8':'7','265000':'373500'}[m[0]],c)
(out/'Candidates76.lean').write_text(c)
s = (lean/'UnifiedOpening.lean').read_text()
opening = s[s.index('noncomputable def opening ('):s.index('end Packed674.Unified')]
opening = opening.replace('finLeaf4Std','lastStd').replace('265000 - 8','373500 - 7')
s = (here/'Cantor.lean').read_text().replace('import Ladder','import Candidates76')
(out/'Cantor76.lean').write_text(s[:s.index('noncomputable def openingSpec')] + opening + 'end Trial.Ladder\n')
b = (lean/'SparsePack005.lean').read_text().replace('commit4 194','commit4 97')
b = b.replace('import UnifiedOpening','import Cantor76').replace('namespace Packed674.Unified','namespace Trial.Ladder').replace('end Packed674.Unified','end Trial.Ladder')
b = b.replace('section ScopeUnifiedProgram\n', 'section ScopeUnifiedProgram\nopen Packed674.Unified (commit4 extendSlice extendClaim)\n')
b = b.replace('open Lvm6\n','open Lvm6\nopen Packed674.Unified (L0_4)\n')
(out/'Batch76.lean').write_text(b)
# Reuse the master refinement proof for low-level VF combinators and the
# unchanged high-level reductions. The public dot products need a separate
# matrix lowering proof. This theorem concerns the private verifier.
r = (lean/'UnifiedRefinement.lean').read_text()
header = r[:r.index('private theorem drawsE2')]
header = header.replace('import UnifiedFast','import Replay\nimport Batch76')
header = header.replace('namespace Packed674.Unified','namespace Trial.Ladder\nopen Trial.Replay Packed674.Unified (padF22)')
header = header.replace('open Trial.Replay Packed674.Unified (padF22)','open Trial.Replay\nopen Packed674.Unified (padF22)')
part = r[r.index('private theorem drawsE2'):r.index('theorem tw_commit_joint')]
part += r[r.index('private theorem lane_eq'):r.index('    split_ifs\n',r.index('private theorem lane_eq'))]
part += '''    unfold lane4KContig
    split_ifs <;> simp
'''
part += r[r.index('  · have hrow : (r.dec π).getD k [] = padRowOf'):r.index('    split_ifs with hs ht',r.index('private theorem lane_eq'))]
part += '''    unfold lane4KContig
    split_ifs <;> simp only [toE2_ofK', toBF64_rowWordF, toE2_zero'] <;> (try simp_all only [Bool.and_eq_true, decide_eq_true_eq]) <;> omega
'''
part += r[r.index('private theorem lane4E2_eq'):r.index('theorem twin (')]
a = part.index('private theorem fv4KStd_eq')
b = part.index('private theorem wGlueE2Std_2L_eq')
c = part.index('private theorem finRowsOK4_iff')
d = part.index('private theorem padN22_map')
part = part[:a] + re.sub(r'\b5\b','6',part[a:b]) + part[b:c] + re.sub(r'\b5\b','6',part[c:d]) + part[d:]
for x,y in [('laneFJoint','lane76'),('finLeaf4Std','lastStd'),('finRowsOK4','finRows76'),
            ('fFin4','fin76'),('openingF','open76'),('glueF2','glue76'),
            ('9 5','9 6'),('20 5 27 5','20 6 27 5'),('22 5 6 27','22 5 7 27'),
            ('2 ^ 43','2 ^ 44'),('64 - 21','64 - 20'),('grp 21 5','grp 20 6'),
            ('grp6T_two_pow (by decide) 5','grp6T_two_pow (by decide) 6'),
            ('NeedInner4 64','NeedInner4 128'),('tw_commit 20 64','tw_commit 20 128'),
            ('lastStd.i 5','lastStd.i 6'),('24137 - 5','24162 - 6'),('517','518'),
            ('private theorem tw_open4_mid','theorem tw_open4_mid')]:
    part = part.replace(x,y)
part = re.sub(r'\b(8|13|14|27|28)\b',lambda m:{'8':'7','13':'14','14':'15','27':'31','28':'30'}[m[0]],part)
helpers = r[r.index('theorem tw_commit_joint'):r.index('private theorem lane_eq')]
helpers = helpers.replace('194','97').replace('commitF','commit76')
twin = r[r.index('theorem twin ('):].replace('programF','program76').replace('end Packed674.Unified','end Trial.Ladder')
header += '\nopen Packed674.Unified (commit4 extendSlice extendClaim batchFJoint sliceF extendF sliceF_dec extendF_dec multiaffine_eqPt22 extend_multiaffine)\n'
(out/'Twin76.lean').write_text(header+part+helpers+twin)
