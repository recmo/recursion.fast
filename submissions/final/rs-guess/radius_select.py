"""Instantiate the leaf selection lemma on both typed witnesses."""
from pathlib import Path


IMPORTS = {
    "RadiusSelect": ("RadiusConstraints","RadiusLocal"),
    "RadiusProtocols": ("RadiusIncome","RadiusSelect"),
    "RadiusGroupBridge": ("RadiusProtocols","RadiusGroupLeaf"),
    "RadiusScalarLeaf": ("RadiusGroupBridge","RadiusGroupScalar","RadiusAuxHistory"),
    "RadiusRoundedLeaf": ("RadiusScalarLeaf","RadiusGroupTotal"),
    "RadiusCellLeaf": ("RadiusRoundedLeaf","RadiusGroupJoin"),
    "RadiusLeafOrder": ("RadiusCellLeaf","RadiusGroupLocal"),
    "RadiusLeafInteger": ("RadiusLeafOrder","RadiusGroupInteger","RadiusGroupSkip"),
    "RadiusBridge": ("RadiusLeafCheck","RadiusBridgeLiteral","RadiusLiteralFast"),
    "RadiusLeafCheck": ("RadiusLeafInteger","RadiusFastProof"),
}


def generate(protocols=False,wide=False,*,module=None):
    if module is None:
        module = "RadiusProtocols" if protocols else "RadiusSelect"
    template = Path(__file__).with_name(module+".lean.in").read_text()
    source = "".join(f"import {name}\n" for name in IMPORTS[module])
    fields = "L K M N BITS A B STOP STEP T CUT HIGH LOW LIMIT COUNT".split()
    from radius_profile import profile
    m0,m1 = profile(wide).marks
    t0,t1 = profile(wide).trials
    for row in [(0,24838,m0,12582912,80,10,1,24,27,389,2000000,295000,14000000,2200,t0),
                (1,1556,m1,6029312,77,500,71,28,30,278,1800000,524288,9000000,6250,t1)]:
        layer = template
        for key,value in zip(fields,row,strict=True):
            layer = layer.replace(f"@{key}@",str(value))
        source += layer
    return source


if __name__ == "__main__":
    print(generate(),end="")
