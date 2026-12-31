import Plane76
import Sponge76
namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- The scanner uses one set of four lookup banks for all sparse terms.
def physicalTerms (r : Result) : List Bridge.Term :=
  typedTerms r.core.wire.ry ++ planeTerms r ++ (linkTerms r.link r.rho).toList

def projection : Project := fun r eq =>
  sponge r eq + Bridge.fastProject eq (physicalTerms r)

theorem project_append (eq : Equation) (xs ys : List Bridge.Term) :
    Bridge.project eq (xs ++ ys) = Bridge.project eq xs + Bridge.project eq ys := by
  have go (ts : List Bridge.Term) (s : FE2) :
      ts.foldl (fun u t => u + Bridge.coefficient eq t) s = s + Bridge.project eq ts := by
    induction ts generalizing s with
    | nil => simp [Bridge.project]
    | cons t ts ih =>
      unfold Bridge.project
      rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + _),zero_add,add_assoc]
  rw [Bridge.project,List.foldl_append,go ys]
  rfl

theorem projection_eq (r : Result) (eq : Equation) :
    projection r eq = withLink (fun x e => sponge x e + typed x e + planes x e) r eq := by
  simp only [projection,physicalTerms,withLink,typed,planes,Bridge.fastProject_eq,project_append,
    add_assoc]

def publicReader (matrix : Matrix) := Opening.reader (build matrix projection)

end Trial.Entry.Capture
