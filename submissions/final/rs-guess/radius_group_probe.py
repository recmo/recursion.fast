"""Check packed range and cut outputs against Lean's independent scalar bounds."""

from radius_batch import BASE, SHIFT, WIDE
from radius_pipeline import Pipeline, Y, U, ceiling
from radius_range_batch import evaluate, curvature


def sample(l,h,j,b,middle):
    pipe = Pipeline([(l,h)],middle,True)
    cols = pipe.inputs(j,b)
    eta = 71 if middle else 50
    values = [z%BASE for z in evaluate(j,b,eta,cols)]
    m1,m0 = (z%BASE for z in cols[4:6])
    one = ceiling(m0*h,Y)
    two = ceiling(ceiling(m1*h,Y)*(Y+max(j,1)*h),Y) if b>=2 else 0
    e,g = (z%BASE for z in curvature(b,*cols[:5]))
    base = ceiling((h-l)**2*b*(b-1),8*10**9)
    raw = [base,e,g,ceiling(e,10000),ceiling(3*g,10000),one,two]

    def ticks(k,rate):
        bot,tip,lo,hi,v = values[k:k+5]
        bot -= WIDE
        tip -= WIDE
        history = ceiling(rate*tip,U)
        scatter = v-eta*20000*history
        assert min(tip,history,scatter) >= 0
        assert lo-SHIFT == bot//(b-j) and hi-SHIFT == ceiling(tip,b-j)
        return f"⟨{bot},{tip},{scatter},{history}⟩"

    def end(k):
        return f"⟨{ticks(k+6,one)},{ticks(k+1,two)},{values[k]-WIDE}⟩"

    return raw,end(0),end(11)


def generate(cases):
    lines = ["import RadiusGroupCutTicks","open RadiusCollect RadiusBinaryBlocks",
             "namespace Probe","set_option maxHeartbeats 2000000"]
    for i,(l,h,j,b,mid) in enumerate(cases):
        assert 0<=l<h<=Y and 0<=j<b
        raw,left,right = sample(l,h,j,b,mid)
        parts = list(map(str,[j,b-j,*raw]))
        lines.extend([f"def s{i} : RangeData := ⟨{','.join(parts)}⟩",
                      f"theorem good{i} : s{i}.Good {l} {h} := by",
                      "  unfold RangeData.Good gapOK baseOK byCap",
                      "  decide +kernel"])
        for x,data in [(l,left),(h,right)]:
            lines.extend([f"def z{i}_{x} : RangeData.EndTicks := {data}",
                          f"theorem check{i}_{x} : s{i}.Check {x} z{i}_{x} := by",
                          "  unfold RangeData.Check Ticks.OK RangeData.idxOK",
                          "  decide +kernel",
                          f"theorem row{i}_{x} : RowOK (coord {l}) (coord {h}) (coord {x}) {j} {b-j} z{i}_{x}.column :=",
                          f"  RangeData.correct s{i} (l:={l}) (h:={h}) (x:={x})",
                          f"  (by decide) (by decide) (by decide) (good{i}) _ check{i}_{x}"])
        pipe = Pipeline([(l,h)],mid,True)
        cuts = pipe.cut(b)
        powers = [pipe.left.miss(max(0,b-k)) for k in (3,2)]
        e,g = (z%BASE for z in curvature(b,pipe.h,pipe.width,pipe.cap,*powers))
        for side,(lo,hi) in enumerate(cuts):
            # A signed word translates back by its lane stride.
            low,high = ((z+BASE//2)%BASE-BASE//2 for z in (lo,hi))
            lines.append(f"def c{i}_{side} : CutTicks := ⟨{low},{high}⟩")
        lines.extend([f"theorem cut{i} : Outward (cutBracket c{i}_0 c{i}_1)",
                      f"    (tailBracket {b} (coord {l}) (coord {h})) := by",
                      f"  apply cut_ticks (l:={l}) (h:={h}) (e:={e}) (g:={g}) (base:={raw[0]})",
                      f"    (by decide) (by decide) {b} c{i}_0 c{i}_1",
                      "  · unfold gapOK baseOK byCap; decide +kernel",
                      "  · unfold CutTicks.OK; decide +kernel",
                      "  · unfold CutTicks.OK; decide +kernel"])
    return "\n".join(lines+["end Probe",""])


if __name__=="__main__":
    print(generate([(0,596,0,1,False),(Y//4,Y//4+100,1,5,True),
                    (Y-100,Y,7,10,False),(0,596,100,203,True),
                    (Y//2,Y,6100,6250,True),(0,596,0,2200,False)]))
