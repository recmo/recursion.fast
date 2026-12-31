import BitLabels

/- Integer checks for the two recovered schedules. These use the separate
   248-bit top band and the 1600/295 short-label split. -/
namespace Recovered
open BitLabels

def layersFor (fourteen : Bool) : List Layer :=
  [if fourteen then ⟨24,14,69020,2246984172101⟩ else ⟨24,15,69020,409640515707226⟩,
   ⟨23,11,6020,51017411029865⟩, ⟨22,9,610,15803743557004⟩]

def domains := [12582912,6029312,2490368]
def widths := [23,9,23,23,23,24,17,30,12,18,18,18,17,12,26,12,13,13,13,13,27]

def grades (fourteen : Bool) : List (List Nat) :=
  [(if fourteen then [229,229,229,229,230,231,232,233,235,236] else List.replicate 10 236)
     ++ [237,238,239,241,243,247] ++ List.replicate 8 248,
   [233,233,233,233,234,235,236,237,238,239,241,243,247] ++ List.replicate 10 248,
   [233,234,235,236,237,238,239,241,243,247] ++ List.replicate 12 248]

def priceOK (l : Layer) (n : Nat) : Bool :=
  let mass := (l.allowance * ((2^40+n-1)/n))^l.draws * 2^139
  let budget := 1895 * 2^(64 + 40*l.draws)
  decide (l.ticket * mass ≤ budget ∧ budget < (l.ticket+1)*mass)

def validProfile (b : Bool) : Bool :=
  let ls := layersFor b
  ls.length == domains.length && ls.length == (grades b).length &&
  (ls.zip domains).all (fun (l,n) => priceOK l n) &&
  (ls.zip (grades b)).all fun (l,row) =>
    row.length == l.height && row.zipIdx.all fun (w,r) =>
      229 ≤ w && w ≤ 248 && (w == 248 || shortOK 1600 l r w) &&
      (33 * 2^51 * l.ticket + 4440) * 2^139 ≤ 295 * 2^w

theorem prices (b : Bool) : validProfile b = true := by cases b <;> decide +kernel

-- Upper bound if each draw asks one domain point and one leaf query
-- plus at most height parent queries. Shared paths only decrease this.
def traceBound (b : Bool) :=
  let fixed := 9 + 157 + 1 + 24 + 25 + 60 + 11 + 2
  fixed + ((layersFor b).map fun l => l.draws * (2 + l.height)).sum

theorem trace_budget (b : Bool) :
    traceBound b = (if b then 1144 else 1170) ∧ traceBound b ≤ 16384 := by
  cases b <;> decide +kernel

def threshold (price : Nat) := (1895 * 2^53) / price
def nonces (b : Bool) : List Nat :=
  let ls := layersFor b
  have : ls.length = 3 := rfl
  [57318,4,57321,57321,57321,171979,1149].map threshold ++ [ls[0].ticket] ++
  [9+ls[0].draws,2339,2431,2531,1488,20].map threshold ++ [ls[1].ticket] ++
  [20,35,41,49,42].map threshold ++ [ls[2].ticket]

-- Reserve 26 optional windows on top of 80 mean waiting times.
theorem capacity (b : Bool) :
    widths.sum = 384 ∧ (nonces b).length = widths.length ∧
    ((nonces b).zip widths).zipIdx.all (fun ((t,w),i) =>
      0 < t && t * (2^w - if [7,14,20].contains i then 26 * 2^20 else 0) ≥ 80 * 2^64) = true := by
  cases b <;> decide +kernel

end Recovered

open Recovered in
def main : IO Unit := do
  IO.println widths
  for b in [true,false] do
    IO.println (nonces b)
    for l in layersFor b, n in domains, row in grades b do
      IO.println ([n, l.draws, l.allowance, l.ticket] ++ row)
