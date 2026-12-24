import PackedVerifier
import CombinedCert
import RecursionFast.Badge

-- Test only. The badge reads V and qV. The inherited extractor and
-- certificate have no role in the test and do not cover the new V.
def main (args : List String) : IO Unit := do
  let some vk := RFBadge.parseHex32 (← IO.FS.readFile (args[0]! ++ "/vk.hex")).trimAscii.toString
    | throw (IO.userError "bad vk")
  let some c := RFBadge.parseHex32 args[1]! | throw (IO.userError "bad statement")
  let bytes ← IO.FS.readBinFile (args[0]! ++ "/proof.bin")
  let some p := RFBadge.parseSigned bytes | throw (IO.userError "file format")
  if Lvm6.Cert.isB p.π then throw (IO.userError "expected inner proof")
  let entry := { Lvm6.CombinedCert.submissionCompact with V := Packed674.verifier }
  unless RFBadge.check entry vk c bytes do throw (IO.userError "inner replay rejected")
  IO.println s!"accepted {p.π.size} proof bytes and {p.tr.length} signed queries"
