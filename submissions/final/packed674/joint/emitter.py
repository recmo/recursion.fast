"""Extend the pinned child emitter with separately verified proof and trace writers.

The original proof uses module-private segment lemmas. Append the new
declarations in that module so each generated proof uses the same lemmas.
"""
from pathlib import Path
import sys

source = Path(sys.argv[1]).read_text()
assert source.rstrip().endswith("end Lvm6.Inner4Ary.Out")
child = source.split("theorem child4OutIR_sem ", 1)[1]
def part(start, end):
    return child[child.index(start):child.index(end, child.index(start))]

print(source.rsplit("end Lvm6.Inner4Ary.Out", 1)[0])
print("""
namespace JointParts

def body (sp : Plan4OutSpec) (tB : ℕ) : XIR :=
  .seq (runSegIR tB sp.preSeg)
  (.seq (open4OutIR tB sp.uOpen0 sp.leafW0 sp.nLvls0 sp.a0Pd0 sp.per0 sp.ht0 sp.nOpen0)
  (.seq (runSegIR tB sp.midSeg)
  (.seq (open4OutIR tB sp.uOpen1 sp.leafW1 sp.nLvls1 sp.a0Pd1 sp.per1 sp.ht1 sp.nOpen1)
        (runSegIR tB sp.postSeg))))

def entries (sp : Plan4OutSpec) : Seg :=
  .cat (.wd (toWord 7)) (.cat (.sh8 1) (.cat (.cp 2 4) (blksF entSeg 6 sp.trBlks)))

def events (tr : Trace) := (logWords tr).tail

theorem words {P : List PE6} {sp : Plan4OutSpec} (hok : plan4OutOk P sp = true)
    (W : ℕ → Word) :
    let tr := readTrace6 (blkLens sp.trBlks) W
    (reassemble4 P tr).data.toList = wordsBytes (sp.proofWordsOf W) ∧
    (sp.proofWordsOf W).length = sp.proofWords ∧
    events tr = segOut W false 0 (entries sp) ∧
    tr.length = (blkLens sp.trBlks).length + 1 := by
  have F := plan4OutFacts_of_ok hok
  set lens := blkLens sp.trBlks
  set tr := readTrace6 lens W""")
print(part("  have hTrEq :", "  have hSignedEq :"))
print("""  refine ⟨by simpa only [reassemble4, List.toList_toArray] using hBodyEq, hPWlen, ?_, ?_⟩
  · unfold events
    rw [hTrEq]
    rfl
  · simp only [tr, readTrace6, List.length_cons, List.length_map, length_walk]

theorem body_sem (I : Array Word) {P : List PE6} {sp : Plan4OutSpec}
    (hok : plan4OutOk P sp = true) (s : St) (hM : Inv s.M) {tB : ℕ}
    (htr : regs ≤ tB) (htw : tB + sp.totalWords < 2 ^ 40) :
    (semXIR I (body sp tB) s).o.toList =
      s.o.toList ++ sp.proofWordsOf (fun u => rd s.M (tB + u)) ∧
    (∀ x, regs ≤ x → rd (semXIR I (body sp tB) s).M x = rd s.M x) ∧
    Inv (semXIR I (body sp tB) s).M := by
  have F := plan4OutFacts_of_ok hok
  set lens := blkLens sp.trBlks
  set W : ℕ → Word := fun u => rd s.M (tB + u)
  simp only [regs] at htr""")
print(part("  have hPreSpan :", "  dsimp only\n  simp only [child4OutIR"))
print("  simp only [body, semXIR_seq]")
s = part("  have hWeq :", "  obtain ⟨o8,")
s = s.replace("⟨s1.M, s1.o.push (toWord (8 * sp.proofWords))⟩", "s").replace(" s i1 (span", " s hM (span")
s = s.replace("  dsimp only at o3 k3 i3\n  rw [hWeq s1.M k1] at o3", "").replace("(k3 x hx).trans (k1 x hx)", "k3 x hx")
print(s)
print("""  refine ⟨?_, kh7, i7⟩
  rw [o7, o6, o5, o4, o3]
  simp only [Plan4OutSpec.proofWordsOf, List.append_assoc, W]

theorem entries_sem (I : Array Word) {P : List PE6} {sp : Plan4OutSpec}
    (hok : plan4OutOk P sp = true) (s : St) (hM : Inv s.M) {tB : ℕ}
    (htr : regs ≤ tB) (htw : tB + sp.totalWords < 2 ^ 40) :
    let p := runSegIR tB (entries sp)
    (semXIR I p s).o.toList = s.o.toList ++ segOut (fun u => rd s.M (tB + u)) false 0 (entries sp) ∧
    (∀ x, regs ≤ x → rd (semXIR I p s).M x = rd s.M x) ∧
    Inv (semXIR I p s).M := by
  have F := plan4OutFacts_of_ok hok
  have hx : okX (entries sp) = true := F.hXTr
  have hd : depthSeg (entries sp) ≤ 9 := by
    have := F.hDTr
    change max 0 (depthSeg (entries sp)) ≤ 9 at this
    omega
  apply runSegIR_sem I s hM hx hd htr htw
  intro W₁ W₂ hEq""")
print(part("      simp only [Plan4OutSpec.trSeg, segOut, Nat.zero_add]", "  rw [hWeq s7.M").replace('Plan4OutSpec.trSeg', 'entries').replace('\n      ', '\n  ').strip('\n')[4:])
print("end JointParts\nend Lvm6.Inner4Ary.Out")
