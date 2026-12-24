"""Stage the joint typed phase over an unpacked rf-cert submission.

Run with BASE OUTPUT. Only affected modules are written into OUTPUT.
The protocol transcript, stack width, and all typed round counts stay fixed.
"""
from pathlib import Path
import re
import sys

joint = Path(__file__).resolve().parents[1]


def section(name, start, stop):
    s = (joint / (name + ".lean")).read_text()
    i = s.index(start)
    return s[i:s.index(stop, i)]


def map_source():
    # Keep one source of truth for the kernel-checked signature projection.
    # This module sits below the circuit, so stage the projection in a local
    # namespace and prove definitional agreement at the typed boundary.
    data = section("JointCircuitSig", "def source ", "structure SignatureCells")
    data += section("JointCircuitView", "def target ", "theorem x_view ")
    proof = (joint / "JointTypedMap.lean").read_text().split("namespace Lvm6.NodeB\n", 1)[1]
    return """
section ScopeJointTypedMap
namespace Lvm6.NodeB
open LeanVM.Parameters Lvm6.Tower32 Lvm6.SPB
set_option autoImplicit false
namespace Typed
""" + data + "end Typed\n" + proof.replace("open Packed674.JointInner.Circuit", "open Typed") + """
end ScopeJointTypedMap

"""


def redirect(s):
    return s.replace("NodeB.ksConstB", "NodeB.jointConst").replace("NodeB.vB", "NodeB.jointV")


def stage(base, out):
    out.mkdir(exist_ok=True, parents=True)

    def save(name, value):
        if value == (base / (name + ".lean")).read_text():
            raise ValueError(f"{name}: expected edits absent")
        (out / (name + ".lean")).write_text(value)

    def read(name):
        return (base / (name + ".lean")).read_text()

    head, tail = read("PackedBundle0259").split("section ScopeLvm6PhBTySpec\n")
    # The old sponge established two independent signed traces. Its row
    # correspondence no longer applies. JointCircuitGood provides the new
    # component bridge, while viewB remains useful for unchanged addresses.
    a = head.index("/-! ## `SGoodB q32 -> SGoodInner4")
    b = head.index("end Lvm6.NodeB", a)
    head = head[:a] + head[b:]
    tail = redirect(tail).replace("NodeB.viewB", "NodeB.Typed.view")
    save("PackedBundle0259", head + map_source() + "section ScopeLvm6PhBTySpec\n" + tail)

    claims = read("Lvm6PhBClaims")
    claims = claims.replace("viewB_eq_vB_add", "jointView_eq_add").replace(
        "ksConstB_eq_zero_of_not_Y", "jointConst_eq_zero_of_not_Y")
    claims = re.sub(r"\bksConstB\b", "jointConst", claims)
    claims = re.sub(r"\bvB\b", "jointV", claims).replace("NodeB.vB_lt", "NodeB.jointV_lt")
    claims = claims.replace("open Lvm6.NodeB (jointV viewB ", "open Lvm6.NodeB (jointV ")
    claims = re.sub(r"\bviewB\b", "NodeB.Typed.view", claims)
    save("Lvm6PhBClaims", claims)

    for name in ["Lvm6VTwBTy", "Lvm6VTwBClaims", "Lvm6VTwBReg", "Lvm6VTwBFast",
                 "Subfield32TwinVTwBFast"]:
        value = redirect(read(name))
        if name == "Lvm6VTwBReg":
            # The digest and statement aliases can cross a two-word boundary.
            value = value.replace("splitAlignB Ti .ks 1 ", "splitAlignB Ti .ks 0 ")
        save(name, value)

    original = read("Lvm6NodeBThm")
    node = original[original.index("import Lvm6NodeBCopy"):original.index("/-- **The Step-16")]
    node = node[:node.index("private theorem tiPure4_eq_of")] + node[node.index("/-- `zViewOf4"):]
    node = re.sub(r"\bviewB\b", "Typed.view", node)
    save("Lvm6NodeBThm", node + "end Lvm6.NodeB\n")


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path(sys.argv[2]))
