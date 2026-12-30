"""Cross-check a fixed template against an independently generated Lean matrix."""
from pathlib import Path
from struct import iter_unpack,pack_into
import subprocess
import sys
import tempfile
from template import variables

for arg in sys.argv[1:]:
    root=Path(arg)
    coeff,moves=variables(root)
    with tempfile.TemporaryDirectory() as tmp:
        for name in ['raw.bin','public.bin','reduce0.inv','reduce1.inv','release.inv']:
            matrix=bytearray((Path('fixture0')/name).read_bytes())
            for i,k,a in iter_unpack('<IIQ',Path(name+'.plan').read_bytes()):
                v=coeff[k] if k<2**31 else a+(moves[k-2**31]<<(0 if name=='release.inv' else 22))
                pack_into('<Q',matrix,8*i,v)
            (Path(tmp)/name).write_bytes(matrix)
            if name=='public.bin':
                print(root,'byte-identical reduced matrix',matrix==(root/name).read_bytes(),flush=True)
        subprocess.run(['./equivalence',tmp,root],check=True)
