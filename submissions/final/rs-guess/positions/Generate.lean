import Matrix

def main (args : List String) : IO Unit := do
  for arg in args do
    match (arg.splitOn "-").map String.toNat! with
    | [h,a,b,g,f,t] => Trial.run arg ⟨h,a,b,g,f,t == 2,22,6⟩ (t == 0)
    | [h,a,b,g,f,2,h0,r] => Trial.run arg ⟨h,a,b,g,f,true,h0,r⟩ false
    | _ => throw <| IO.userError "h-a-b-g-f-mode[-h0-r]"
