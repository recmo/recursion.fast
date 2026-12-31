import DynamicMatrix76Compact
import Rate3PhiCorrection
import Batteries.Tactic.OpenPrivate

namespace Trial.Entry.DynamicMatrix
open private Compact.word from DynamicMatrix76Compact
set_option autoImplicit false

-- Decode four URL-safe base64 digits into three bytes. The last group
-- uses zero digits for padding. All decoded data still passes through
-- Compact.setup and the same checked comparison as uncompressed input.
def restoreHint (s : String) (compressed expanded : Nat) : Option String := do
  let src := s.toUTF8
  guard (src.size = (compressed + 2) / 3 * 4)
  let mut out := ByteArray.emptyWithCapacity (compressed + 2)
  for i in [:src.size/4] do
    let x := word src (4*i) 4
    out := ((out.push (x/65536).toUInt8).push (x/256).toUInt8).push x.toUInt8
  let bytes ← Lvm6.V.expandRate3Block (out.extract 0 compressed) expanded
  String.fromUTF8? bytes

end Trial.Entry.DynamicMatrix
