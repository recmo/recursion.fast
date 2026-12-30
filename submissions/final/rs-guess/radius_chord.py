"""Generate one shared clipping partition per layer for kernel replay."""
import json
from pathlib import Path

from radius_moments import SCALE, shared_chords, tail_table, upper_power
from radius_arithmetic import up

GRID = 1 << 20


def generate(wide=False):
    data = json.loads(Path(__file__).with_name("radius_cclose.json").read_text())
    parts = ["import RadiusHistoryClip", "open RadiusChord RadiusHistory", "set_option maxHeartbeats 20000000",
             "set_option maxRecDepth 8192", "namespace RadiusChordTables"]
    from radius_profile import profile
    marks = profile(wide).marks
    for layer, params in enumerate(((24838,marks[0],100),(1556,marks[1],142))):
        rows,pieces = shared_chords(*params,data)
        # Scale the abscissa by GRID and the ordinate by SCALE * GRID².
        # Move the common lower bound -6 to zero for natural arithmetic.
        def height(z):
            return (int(z)+6*SCALE)*GRID**2

        k,m,eta = params
        degree,table = tail_table(*params,GRID)
        A,B = (10,1) if layer == 0 else (500,71)
        denom = 1000 if layer == 0 else 100

        def source(i):
            if i == 1:
                return ".second"
            if i < 2:
                raise ValueError(f"Unknown clipping source {i}")
            j = table[(i-2)//2][0]
            flip = i % 2 == 1
            n = up(denom*degree*(m-k if flip else k),m)
            cap = upper_power(j,n,denom)
            return f".tilt {str(flip).lower()} {j} {n} {denom} {cap}"

        rs = [f"⟨{height(c)},{100*int(b)*GRID},{100*int(h)}⟩" for c,b,h in rows]
        ps = [f"⟨{l},{r},{height(u)},{height(v)},{source(i)}⟩" for l,r,u,v,i in pieces]
        parts += [
            f"def rows{layer} : List Row := [{','.join(rs)}]",
            f"def pieces{layer} : List Piece := [{','.join(ps)}]",
            f"def params{layer} : Shape := ⟨{k},{m},{eta},{degree}⟩",
            f"theorem bounds{layer} : pieces{layer}.all (endpoints params{layer}) = true := by decide +kernel",
            f"#print axioms bounds{layer}",
            f"theorem pass{layer} : chain rows{layer} {GRID} 0 pieces{layer} = true := by decide +kernel",
            f"#print axioms pass{layer}",
            f"theorem all{layer} : Dominates rows{layer} {GRID} pieces{layer} := chain_sound (by decide) pass{layer}",
            f"#print axioms all{layer}",
            f"theorem certified{layer} : Certified params{layer} rows{layer} := certify (by decide) bounds{layer} all{layer}",
            f"""theorem layer{layer} {{α ι : Type}} [Fintype α] [Fintype ι] (P : Maximum α ι)
    (global : P.Global) (ha : P.A = {A}) (hb : P.B = {B}) :
    ValidChoice params{layer} rows{layer} P := by
  apply all_choices P certified{layer} global (by decide)
  · rw [ha,hb]; decide
  · rw [ha,hb]; norm_num [params{layer}]
  · norm_num [params{layer}]
  · norm_num [params{layer}]
#print axioms layer{layer}

theorem history{layer} {{α ι : Type}} [Fintype α] [Fintype ι] (P : Maximum α ι)
    (global : P.Global) (ha : P.A = {A}) (hb : P.B = {B}) :
    HistoryChoices params{layer} rows{layer} P :=
  (layer{layer} P global ha hb).history
#print axioms history{layer}""",
        ]
    return "\n".join(parts+["end RadiusChordTables",""])


if __name__ == "__main__":
    print(generate(),end="")
