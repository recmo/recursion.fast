"""Three template inputs and one all-zero regression case."""
from hashlib import shake_256
from pathlib import Path
import struct
import subprocess
import sys
import shutil

here = Path(__file__).resolve().parent
for side in range(4):
    target = Path(f'fixture{side}')
    target.mkdir()
    for name in ('check','reduce'):
        shutil.copyfile(name,target/name)
        (target/name).chmod(0o755)
    # Complement every position bit to exercise every routing address.
    wire = 0
    trace = bytearray()
    for level,count in enumerate((7,4)):
        for i in range(count):
            d = shake_256(bytes([level,i])).digest(32)
            x = int.from_bytes(d,'little') ^ ((side%2)*((1<<256)-1))
            h=20 if level else 22
            for k in range(128//h):
                # Distinct cosets make the 31 vanishing values distinguishable.
                shift=h*k+15
                coset=32+(i*5+k)%32 if not level else 8+(i*6+k)%8
                if side==2: coset=(1<<(h-17))|((x>>shift)% (1<<(h-17)))
                mask=(1<<(h-15))-1
                x=(x&~(mask<<shift))|((coset^(mask if side==1 else 0))<<shift)
            if side==3: x=0  # Repeated zero positions, including zero vanishing values.
            if i==0:
                x &= ~(((1<<20)-1)<<172)
                wire |= ((x%(1<<172)) | ((x>>192)<<172)) << (236*level)
            else:
                trace.extend(struct.pack('<Q',32)+last+x.to_bytes(32,'little'))
            last=x.to_bytes(32,'little')
    # Only the public part of the driver input is used here.
    (target/'sample').write_bytes(struct.pack('<Q',59)+wire.to_bytes(59,'little')+
                                  struct.pack('<Q',9)+trace+bytes(597*8))
    subprocess.run([sys.executable,'-B',here/'public_matrix.py','sample','--final'],cwd=target,check=True)
