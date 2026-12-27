"""Specialize the checked shared extractor to the internal transcript."""
from pathlib import Path
from hashlib import sha256
import re
import sys

src, dst = map(Path, sys.argv[1:])

# Refuse to apply offset substitutions to a different generator revision.
expected = {
    'SharedPlans.lean': '9bc99ef6b6ffca04fae76f9ab81144e312ac2fe3ad671feefd6d1b266486ab68',
    'SharedUnified.lean': 'c5f0546d276d8386d0f3845ba6666127120b5b48bcebe19e9849547839ac50d0',
    'SharedHidden.lean': 'd195ed195f1109ab337ca76752cf1d71ad5a054dc6c1c55f18213f20b3142e40',
    'SharedPulls.lean': 'fceb78c34a22842a829701240c392162926b8a2a09ec64e37257150b51660627',
    'SharedSeed.lean': '4ea26cc37e8cf8fed6780c873b80fccd78e1de0b1d0e9865230b77538ce943f2',
    'SharedFold.lean': 'a3328db7ab333d2d7cc01355e1b7a1ab986d279f997446de864ff841a6c7f45d',
    'SharedRoutes.lean': 'dc1952eec20c7449d961d0920ba59521d8ff2330e340580e8661729cdeb69a08',
    'SharedPolicy.lean': '026652b870b7fa0bd34c98fe9461d94edd88afe3a8fe50918ed83f98ee1ff5e1',
    'SharedExceptions.lean': '720350beef026218c771e0b19acdebcf712f4ce77ff97409f6be68f2c0650560',
    'SharedTrail.lean': '1963219dd03331350591612c507b7eb92ad9bce19a1844e0519ce43a5983fc70',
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

# Three extra draws precede every opening. Keep the existing mask law
# and charging split, with the events assigned to the new transcript.
def prob_name(part):
    return 'PrivateCandidates' if part == 'Seed' else 'Private'+part

probability = 'Plans Unified Hidden Pulls Seed Fold Routes Policy Exceptions Trail'.split()
for part in probability:
    s=(src/('Shared'+part+'.lean')).read_text()
    for dep in probability+['Pipeline','Finish']:
        s=s.replace('import Shared'+dep+'\n','import '+prob_name(dep)+'\n')
    if part == 'Plans':
        s='import PrivateLate\n'+s
        s=s.replace('bindingCost retro','bindingCost privateRetro')
        s=s.replace('law (budget e)', 'jointLaw _ (budget e) privateRetro privateRetro_law')
        s=s.replace('![198,250,272]', '![201,253,275]')
    if part == 'Unified':
        s=s.replace('import PrivatePipeline','import PrivateTerminal')
        a=s.index('def price (e : Events)')
        s=s[:a]+s[a:].replace('bindingCost retro','bindingCost privateRetro').replace('retro_law','privateRetro_law')
        s=s.replace('import SharedAcceptance','import PrivateDispatch')
        s=s.replace('SharedReader.verify','Internal.verify')
        s=s.replace('SharedReader.query_bound vk H c π','Internal.verify_queries vk c π H')
    if part == 'Hidden':
        s=s.replace('JointBinding.retro','JointBinding.privateRetro')
        s='import PrivateUnified\n'+s
    if part == 'Policy':
        s=s.replace('![2,167,219]','![2,170,222]').replace('![150,202,254]','![153,205,257]')
        s=s.replace('![149,201,253]','![152,204,256]')
    if part == 'Trail':
        s='import PrivateExceptions\nimport PrivateBytes\n'+s[s.index('/-! ## Trail -/'):]
        s=change(s,{4496:3904,5568:4976,10440:9848,880:160,6232:5664,11104:10536,
                    4592:4000,5664:5072,10536:9944,664:688})
        s=s[:s.index('  have fit : virtualSamples')] + s[s.index('  obtain ⟨eq,size⟩ := sample_span'):]
        s=s.replace('17888 ≤ v.size','15592 ≤ v.size').replace('obtain ⟨_,div,cap⟩ := span_valid p','obtain ⟨_,div,_⟩ := span_valid p\n  have cap := live_span p')
    if part in ('Routes','Trail'):
        s=s.replace('RootIn.classify','TrialRootIn.classify').replace('rootLayer pre','trialRootLayer pre')
        s='import PrivateCutoff\n'+s.replace('RootEntry','TrialRoot').replace('(tree k).pair 1','Trial.pair (tree k) 1')
        s=s.replace('frozen_sub','trial_frozen_sub').replace('frozen_prefix','trial_frozen_prefix')
    emit(prob_name(part),s)
