"""Isolate the dynamic coefficient computation for native Lean timing.

Emit a standalone Lean module using the repository's executable definitions.
Supply the elaborated subspace constants and schedule metadata outside timing.
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
lean = here.parents[1]/'lean'
rf = here.parents[3]/'RecursionFast'
m = (here/'Matrix.lean').read_text()
d = (here/'Dynamic.lean').read_text().replace('measure','timeTrial')
k = (rf/'Library/KeccakFast.lean').read_text()
o = (rf/'Contract/Oracle.lean').read_text()


def section(source,start,end):
    a=source.index(start)
    print(source[a:source.index(end,a)])


print('import Std\nabbrev Digest := Vector UInt8 32')
section(o,'inductive OProg','/-- A query log')
print('namespace OProg\nvariable {α : Type}')
section(o,'def bind ','end OProg')
section((rf/'Library/Oracle.lean').read_text(),'def run ','/-- **A log')
print('end OProg\nnamespace Keccak\ndef rate := 136')
section((rf/'Contract/Hash/Keccak.lean').read_text(),'def rc :','\n\n')
section(k,'structure S25','/-- The words as')
section(k,'@[inline] def rotK','theorem rotl_1')
section(k,'@[inline] def thetaF','def keccakFF')
section(k,'def keccakFF','\n\n')
section(k,'@[inline] def byteAt','/-! ### `digestB`')
print('end Keccak')
section(m,'structure Config','def Config.shape')
print('''structure Open4Q where
  h : Nat
  t : Nat
  per : Nat
  path4 : Nat
deriving Inhabited
def capChunkOffset4 (i : Nat) := 4*(i%16)+73*(i/16)
structure FK where
  val : UInt64
deriving Inhabited
instance : OfNat FK 1 := ⟨⟨1⟩⟩
instance : Add FK := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
def kOf (i : Nat) : FK := ⟨i.toUInt64⟩
namespace FK''')
section((lean/'LvmSchedule.lean').read_text(),'@[inline] def reduce (lo hi','\n\n')
print('end FK')
section((lean/'Lvm6VMulB.lean').read_text(),'@[inline] def bmul64','@[inline] def m2B')
section(m,'def pack ','open Lvm6.V in')
section(m,'@[inline] def fastMul','theorem fastMul_eq')
print('def constants := (',Path(sys.argv[1]).read_text(),
      ': List (UInt64 × UInt64)).toArray.map fun (a,b) => (FK.mk a,FK.mk b)')
section(m,'def factors','-- Keep only')
print(d[d.index('def prepare'):d.index('#eval')].replace(
    'opensOnly4 c.shape.levels (items c.shape)',
    '[⟨22,c.a,5,8⟩,⟨c.h,c.b,128/c.h,(c.h-6+c.h%2)/2⟩]'))
print('def main : IO Unit := do')
for line in d.splitlines():
    if line.startswith('#eval '):
        print('  '+line[6:])
