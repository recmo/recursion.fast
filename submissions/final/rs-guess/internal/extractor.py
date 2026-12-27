"""Specialize the checked shared extractor to the internal transcript."""
from pathlib import Path
from hashlib import sha256
import re
import sys

src, dst = map(Path, sys.argv[1:])

# Refuse to apply offset substitutions to a different generator revision.
expected = {
    'SharedHistory.lean': '6e1aa8f0171e7a9289ac20d86aae2e2d94e1ab2f15f735026186e793012aff51',
    'SharedReplay.lean': '7674fce49c40db83a8f3f8c37c856953749b55511afc7c649281138081dd8a1a',
    'SharedPath.lean': '4353d48e4ca1a6ffd2ee8b1fbffbd6af6a943cc44285671dc35b1260f78f3aea',
    'SharedLayer.lean': '1f41a99d6c3ed97b9443d4db2f3f1104eb4bb94bfdca1e75b584b6e998eabc27',
    'SharedCarry.lean': 'dc7ee93520aaa374915c787c377f7bd1b3db6b62c266e9f31217e328b9703840',
    'SharedRun.lean': 'b618c1048d1993afd4fc4e3f97874eda12140efb6a9fd712715d8186ee1abfae',
    'SharedChain.lean': 'f4bb15bfb65439b3132bfe58550a8dd6a8b49f6586d776ff91a7f4e32b0f8500',
    'SharedPipeline.lean': '4f1317b0453e1473f8fc2b0f87e5f6bd9a743bb59aa501e385353ef3a0a93477',
    'SharedPrefix.lean': 'c8f8ffaa59ec09d2ef1efff17cdfd3b7c0d9444c3df75aa9e4596dbb8a684c0a',
}
for name, digest in expected.items():
    if sha256((src / name).read_bytes()).hexdigest() != digest:
        raise ValueError(f'Unexpected bit-packed module {name}')

dst.mkdir(parents=True, exist_ok=True)

def emit(name, text):
    (dst / (name+'.lean')).write_text(text)
def change(s, ns):
    return re.sub(r'\b[0-9]+\b', lambda m: str(ns.get(int(m[0]),m[0])), s)

s=(src/'SharedPrefix.lean').read_text()
s=s.replace('import SharedReader','import PrivateVerifier')
s=s.replace('other six bits are in word 547','other five bits are in word 461')
s=s.replace('SharedPrefix','PrivatePrefix').replace('SharedLayout.slots','Internal.slots')
s=s.replace('Machine.Chain\nopen RecursionFast','Machine.Chain.Private\nopen RecursionFast',1)
s=s.replace('end Packed674.Machine.Chain\n','end Packed674.Machine.Chain.Private\n')
s=s.replace('Lvm6.CompactB Machine.Chain\n','Lvm6.CompactB Machine.Chain Machine.Chain.Private\n')
s=s.replace(') 6',') 5').replace('64*word + 6','64*word + 5').replace('decide : 6 ≠','decide : 5 ≠')
s=change(s,{135:39,136:40,547:461,4376:3688,5896:5208,6152:5464,557:471,
            1937:1851,709:623,47168:41664,562:476,574:488,1189:1103,
            103:1,2020:1949,840:120,4456:3768,4592:3904,5120:4552,15496:14808})
s=s.replace('def fields := headerSlots ++','''-- Slots 3..6 will be filled from the statement on the extractor tape.
def fields := headerSlots.take 3 ++ List.replicate 12 (0,65) ++''')
s=s.replace('def virtualPrefix','''def statementCopies := (List.range 4).map fun i => (false,i,denseBase+3+i)

def code : XIR := .seq plan14.code (cpsIR statementCopies)

theorem code_static : WF code ∧ NoLoopT code ∧ hasOut code = false ∧
    sizeIR code ≤ 72500 ∧ ∀ t, cost code t ≤ 99000 := by
  obtain ⟨a,b,c,d,e⟩ := resources
  refine ⟨⟨a,wf_cpsIR _⟩,⟨b,noLoopT_cpsIR _⟩,?_,?_,?_⟩
  · simp [code,hasOut,c,hasOut_cpsIR]
  · have h := sizeIR_cpsIR statementCopies
    rw [show statementCopies.length = 4 by decide] at h
    simp only [code,sizeIR]; omega
  · intro t
    have h := cost_cpsIR t statementCopies
    rw [show statementCopies.length = 4 by decide] at h
    specialize e t
    simp only [code,cost]; omega

def virtualPrefix''')
s=s.replace('Lvm6.CompactB Machine.Chain Machine.Chain.Private','Lvm6.CompactB Machine Machine.Chain Machine.Chain.Private')
emit('PrivatePrefix',s)

# Reuse the certified scanner, correcting byte offsets and challenge indices.
# The static program check is independent of the later acceptance argument.
s=(src/'SharedChain.lean').read_text().replace('import SharedPrefix','import PrivatePrefix')
s=change(s,{4456:3768,5528:4840,10400:9712,5464:4776,10336:9648,14440:13752,1938:1852})
s=s[:s.index('namespace Packed674.Machine\nopen RecursionFast Lvm Lvm.T Lvm6 Lvm6.Balanced\nset_option autoImplicit false\nset_option maxHeartbeats 550000\nset_option maxRecDepth 8000\n\n/-- The physical tape')] + 'end\n\n' + s[s.index('/- Tagged stage -/'):]
s=s[:s.index('namespace Packed674.Columns14.SharedDense')] + s[s.index('namespace Packed674.Columns14.SharedChain'):]
s=s[:s.index('/-! ## ChainRun')] + s[s.rindex('namespace Packed674.Columns14.Tagged'):s.index('def terminal : XIR :=')] + 'end Packed674.Columns14.Tagged\n'
s=s.replace('def schedule : List Span := SharedLayout.replay','''open Machine.Chain (draws)

def schedule : List Span :=
  let d := Front.logicalSize - Internal.logicalSize
  [(0,0),(0,56)] ++ draws 120 40 29 ++ msgsAux [] Internal.schedule 256 96 ++
    [(6984-d,56)] ++ four (7040-d) ++ bridge (7856-d) 2 3840 ++ four (11912-d) ++
    bridge (12728-d) 2 3072 ++ four (16016-d)''')
s=s.replace('SharedDense.plan14.code','PrivatePrefix.code').replace('SharedDense.resources','PrivatePrefix.code_static')
s=s.replace('2020 * 8','1949 * 8').replace('271','274').replace('0 => 150 | 1 => 202 | 2 => 254','0 => 153 | 1 => 205 | 2 => 257').replace('startAt k ≤ 254','startAt k ≤ 257')
emit('PrivateChain',s)
s=(src/'SharedPipeline.lean').read_text().replace('import SharedChain','import PrivateChain')
s=s[:s.index('theorem trial_terminal_size')] + '''theorem private_size : sizeIR trial_terminal = 466350 := by decide +kernel

theorem private_program_size : (Unified.Machine.machine trial_terminal).body.size ≤ progCap :=
  Unified.Machine.program_size trial_terminal (by rw [private_size]; decide)

theorem private_program_words :
    (Unified.Machine.machine trial_terminal).body.size = 1027085 := by
  rw [Unified.Machine.program_words, private_size]
end Packed674.Columns14.Tagged
'''
a=s.rindex('namespace Packed674.Columns14.Tagged')
emit('PrivateTerminal','import PrivateRoot\n\n'+s[a:].replace('prepareInputs','bitPrepare').replace('stageInputs','bitInputs'))
emit('PrivatePipeline',s[:a])

# The opening authentication and decoder use the same three layers.
# Transcript offsets after the front are handled separately.
s=(src/'SharedReplay.lean').read_text()
s=s[:s.index('section\nnamespace Packed674.Columns14.SharedChain')]
s=s.replace('import SharedHistory','import PrivateStage').replace('Columns14.SharedReader','Columns14.Internal')
emit('PrivateReplay',s)
for part in ['Path','Layer','Carry','Run']:
    s=(src/('Shared'+part+'.lean')).read_text()
    for dep in ['Replay','Pipeline','Path','Layer','Carry']:
        s=s.replace('import Shared'+dep+'\n','import Private'+dep+'\n')
    if part == "Path":
        s=s.replace("if_neg (by omega)", "ite_eq_right (by omega)")
        s=s.replace("simpa [targetLenMchg, sortLeaf, payloadSize, *] using h",
                    "simp [targetLenMchg, sortLeaf, payloadSize, *]")
    if part == 'Run':
        s='import PrivateTerminal\n'+s.replace('RootEntry','TrialRoot').replace('stageInputs','bitInputs').replace('prepareInputs','bitPrepare')
        for name in ['TrialCaptured','TrialFacts']:
            s=s.replace(name+' (π : Proof)',name+' (c : Digest) (π : Proof)')
            s=s.replace(name+' π L',name+' c π L')
        s=s.replace('SharedDense.virtual14 π','PrivateEntry.replayPrefix c π')
    emit('Private'+part,s)

# The first 56 bytes seed the transcript. The ordinary front now starts
# at byte 120 and the first opening block starts at replay index 153.
offsets = {840:120, 976:256, 5120:4552, 4456:3864, 4496:3904, 4592:4000,
           664:688, 15496:14904, 5256:4688, 5312:4744, 4648:4056,
           10184:9616, 9520:8928, 14288:13720, 13624:13032,
           149:152, 150:153, 167:170, 202:205, 219:222, 254:257, 271:274}
def shift_route(s):
    s=s.replace('(0,840)','(0,56)').replace('front.extract 0 840','(front.extract 0 120).extract 0 56')
    s=s.replace('v.extract 0 840','v.extract 0 56')
    s=s.replace('SharedLayout.frontSpans','privateSpans').replace('SharedLayout.replay_layout.1','privateLength')
    s=s.replace('SharedLayout.','Internal.').replace('Front.startState','BEEP.Grid.privateStart')
    return change(s,offsets)

s=(src/'SharedHistory.lean').read_text()
s='import PrivateView\n\n'+s[s.index('section ScopePackedExtChainFront'):]
s=s.replace('theorem front_route','''def privateSpans := msgsAux [] Internal.schedule 256 96

theorem privateLength : privateSpans.length = 120 := by decide +kernel

theorem front_route''')
emit('PrivateHistory',shift_route(s))

s=(src/'SharedReplay.lean').read_text()
s=s[s.index('section\nnamespace Packed674.Columns14.SharedChain'):]
s=s[:s.index('end Packed674.Columns14.SharedChain\nend',s.index('theorem HistoryAt.captured'))]+'end Packed674.Columns14.SharedChain\nend\n'
s=s.replace('SharedReader.rows_trace','Internal.rows_trace')
s=s.replace('(early : (l == .last) = false) (anchor :','(early : (l == .last) = false) (_anchor :',1)
s=s.replace('structure ScheduleFit','''def privateInitial : List Span := [(0,0),(0,56)] ++ draws 120 40 29

structure ScheduleFit''')
s=s.replace('unfold schedule SharedLayout.replay at f','unfold schedule at f')
s=s.replace('Fits 0 initialSpans','Fits 0 privateInitial').replace('((initialSpans ++','((privateInitial ++')
s=s.replace('i : initialSpans.length','i : privateInitial.length')
s=s.replace('theorem HistoryAt.captured {e', 'theorem HistoryAt.captured {stmt : Digest} {e')
s=s.replace('SharedDense.virtual14 pi','PrivateEntry.replayPrefix stmt pi')
emit('PrivateRoute','import PrivateHistory\nimport PrivateReplay\n\n'+shift_route(s))
