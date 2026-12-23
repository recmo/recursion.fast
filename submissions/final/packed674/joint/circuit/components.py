"""Specialize the two typed replay proofs to the joint sponge.

Only the signature inputs and outputs change. Keep the replay derivations
from the pinned verifier verbatim, including the recursive Phi accumulator.
"""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()


def section(begin, end):
    return source.split(begin, 1)[1].split(end, 1)[0]


print('import JointCircuitView')
print('namespace Packed674.JointInner.Circuit')
print(section('namespace Lvm6.Inner4Ary.Node', '/-! ## 1. Generic'))
print('open Lvm6.Inner4Ary.Node Lvm6.Tower32')
hidden = ['decode6_eq_wsOfQ4', "sigAt'_eq_sigOfQ4", 'plan4OkB_full', 'hsA_of_ok',
             'leaf4_replay_of_ok', 'hdr4OfProof_pure4_eq', 'pure4_replay_of_ok']
for name in hidden:
    print(f'open private Lvm6.Inner4Ary.Node.{name} from Lvm6Inner4Node')
print('''
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

structure Component (F : ByteArray → List NV4 → Bool) (P : List PE6)
    (mode : Bool) (vk c : Digest) (tr : Trace) (σ : Sig) (md : Digest)
    (copy : Nat) (q : Stack) : Prop where
  hdr : ChildHdr4 mode vk c tr
  caps : ∀ e ∈ tr, e.1.size ≤ queryCap
  replay : (VInner4Fast F vk c (reassemble4 P tr)).runSeq tr = some true
  signed : SigOk vk md σ = true
  stream : ∃ ws : List Word, ws.length = 2^16 ∧
    (∀ i < 2^15, ws.getD i 0 = BF64.toBitVec (q (2^15 * (10+copy) + i))) ∧
    (wordsBytes ws).take (hashedLen6 P) = tagTrace :: traceBytes tr ∧
    PadOkB (wordsBytes ws) (hashedLen6 P)
''')

for leaf in [True, False]:
    name = 'leaf4' if leaf else 'pure4'
    copy = 'copy' if leaf else '0'
    mode = 'true' if leaf else 'false'
    mem = 'memOf ly (zViewOf4 (tiLeaf4At copy ly) pw q)' if leaf else \
          'memOf lyP (zViewOf4 (tiPure4Of lyL lyP) pw q)'
    fact = 'hPlanL plans4_static_facts.1 plans4_static_facts.2.2.1 hHi0L' if leaf else \
           'hPlanP plans4_static_facts.2.1 plans4_static_facts.2.2.2.1 hHi0P'
    body = section('theorem '+name+'_childOk_of_wiring_at_explicit', '  rwa [hdecEq, hsigEq] at hCh')
    body = body.replace('{isB2 : Bool} ', '').replace('    (hCopyB : copy = 0 → isB2 = false)\n','')
    body = re.sub(r'    \(hS : SGoodInner4 .*?\n',
                  f'    {{physical : Stack}} (hs : Sponge physical)\n    (hcells : SignatureCells {mode} physical ({mem}).k)\n', body)
    body = body.replace('ChildOk4 (guardGate4', 'Component (guardGate4')
    body = body.replace(f'(sigOfQ4 {copy} q) := by',f'(sigOfQ4 {copy} q) (stDigest (st physical 2751)) {copy} q := by')
    body = re.sub(r'  obtain ⟨hSigKS, hMd⟩ := .*?\n','  have hSigKS := sig_inputs hs hcells\n',body)
    body = body[:body.index('  have hTrDig')] + f'''  have hTag := stream_of_laneLink4 {fact} hLink
  have hSig : SigOk vk (stDigest (st physical 2751)) (sigAt' M.k sigI4.sg) = true := by
    rw [← hVk, ← md_eq hcells]
    exact hSigOkRaw
''' + body[body.index('  have hP1 : plan'):]
    body = body[:body.index('  have hCh : Component')] + body[body.index('  have hdecEq :'):]
    for helper in hidden:
        body = body.replace(helper, 'Lvm6.Inner4Ary.Node.'+helper)
    print('theorem '+name+'_component'+body)
    print('''  rw [← hdecEq, ← hsigEq]
  refine ⟨hHdr, tr_caps_of_plan ''' + ('hPlanL' if leaf else 'hPlanP') + ''' hLink.size, hReplay, hSig,
    ws, hwsLen, ?_, hTag, hPad⟩
  intro i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hwsLen]; omega), Option.getD_some]
  simp only [ws, wsOf, List.getElem_map, List.getElem_range]
  rw [hStreamQ i hi]
  rfl
''')
print('end Packed674.JointInner.Circuit')

# Reuse the static, kernel-verified addresses of the typed KS registers.
print('namespace Packed674.JointInner.Circuit')
print(section('namespace Lvm6.Inner4Ary.Node', '/-! ## 1. Generic'))
print('open Lvm6.Inner4Ary.Node Lvm6.Tower32')
print('''
theorem aliases {ti : TInst6} {copy : Nat}
    (hcopy : copy = 0 ∨ copy = 1)
    (hks : ksAliasPB (ksPInner4 copy (decide (copy = 0))) ti = true)
    (pw : Nat → FK) (q32 : Stack) :
    SignatureCells (decide (copy = 1)) (unpackStack32 q32)
      (memOf ti.lay (zViewOf4 ti pw (view q32))).k := by
  let q := view q32
  let isB2K := decide (copy = 0)
''')
print('  have hs := ksAliasPB_zView4 hks pw q' +
      section('  have hs := ksAliasPB_zView4 hks pw q', '  have hxorEq : ∀ (st : RecursionFast.Keccak.State)'))
print('''
  refine ⟨fun r hr l hl => ?_, fun r hr l hl => ?_, fun l hl => ?_⟩
  · rw [hxCell r hr l hl, x_view q32 copy r l hcopyLt hr hl]
  · rw [hyCell r hr l hl, y_view q32 copy r l hcopyLt hr hl]
  · rw [hmdCell l hl, md_view q32 _ l (by unfold isB2K; rcases hcopy with rfl | rfl <;> decide) hl]

end Packed674.JointInner.Circuit
''')
