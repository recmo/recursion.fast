import BitLabels

/- Numerical obligations for the 14/11/9 experiment. These use the same
   agreement and list assumptions as JointPrice. No verifier refinement
   or proof of the underlying agreement estimates is assumed here. -/
namespace Draw14
open BitLabels

def schedule : List Layer :=
  [⟨24,14,112020,36119157318⟩, ⟨22,11,8120,11863683815⟩, ⟨22,9,770,4780808441939⟩]

def points : List Nat := [15204352,3801088,2752512]
def widths : List Nat := [36,36,29]

def priced (l : Layer) (points t : Nat) : Bool :=
  let preimages := (2^40 + points - 1) / points
  decide (t * (l.allowance * preimages)^l.draws * 2^139 ≤ 1895 * 2^(64 + 40*l.draws))

theorem tight :
    (schedule.zip points).all (fun (l,n) =>
      priced l n l.ticket && !priced l n (l.ticket+1)) = true := by decide +kernel

theorem old_tickets_fail :
    ((schedule.zip layers).zip points).map
      (fun ((l,old),n) => priced l n old.ticket) = [false,false,true] := by decide +kernel

-- JointPrice.excess with the new draws. H counts the additional marked
-- sites allowed for a subtree. No independence of signed traces is used.
theorem excess {l : Layer} {n m H : Nat} (row : (l,n) ∈ schedule.zip points)
    (size : m ≤ l.allowance + H) :
    l.ticket * (m * ((2^40 + n - 1) / n))^l.draws * 2^139 * l.allowance^l.draws ≤
      1895 * 2^(64 + 40*l.draws) * (l.allowance + H)^l.draws := by
  have h := List.all_eq_true.mp tight (l,n) row
  have paid := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  refine Nat.le_trans ?_ (Nat.mul_le_mul paid (Nat.pow_le_pow_left size l.draws))
  rw [Nat.mul_pow, Nat.mul_pow]
  exact Nat.le_of_eq (by ac_rfl)

-- The old widths need only be sufficient. They may cease to be minimal.
theorem labels :
    schedule.length = widths1600.length ∧
    (schedule.zip widths1600).all (fun (l,row) =>
      row.length == l.height && row.zipIdx.all fun (b,r) =>
        229 ≤ b && b ≤ 248 && (b == 248 || shortOK 1600 l r b)) = true := by
  decide +kernel

theorem reserve :
    (schedule.zip layers).all (fun (l,old) =>
      l.draws ≤ old.draws && l.ticket ≤ old.ticket && l.allowance == old.allowance &&
      33 * 2^51 * l.ticket + 4440 ≤ 54 * 2^93) = true := by decide +kernel

-- Room for 44 disjoint batches, each with expected successes at least one.
theorem nonce_space :
    (schedule.zip widths).all (fun (l,bits) =>
      44 * ((2^64 + l.ticket - 1) / l.ticket) ≤ 2^bits) = true := by decide +kernel

end Draw14

open Draw14 BitLabels in
def main : IO Unit := do
  for l in schedule, n in points, bits in widths, row in widths1600 do
    IO.println ([l.height, l.draws, l.allowance, l.ticket, n, bits] ++ row)
