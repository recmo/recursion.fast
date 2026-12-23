/-- Cache the equality tables that depend only on an endpoint, before
    contracting against each of the four evaluation points. -/
structure Endpoint where
  top : Bool
  point : List FE2
  digit : Pages
  page : Pages
  chunk : Pages
  block : Pages
  tail : FE2

def endpoint (top : Bool) (r : List FE2) : Endpoint :=
  let p := r.drop 7
  let v := (eqTable p).read
  ⟨top,r,if top then eqAtFB (r.take 7) else (eqTable (r.take 7)).read,
    v,(eqTable (p.take 2)).read,(eqTable (p.drop 2)).read,
    sumRangeFE2 9 (fun j => v (20+j))⟩

def Endpoint.state (x : Endpoint) (lo : List FE2) (ctx : DotContext) (b : Periodic.Basis) : State :=
  let low := digitPair 7 x.point lo
  let tail := m2B x.tail (ctx.low 127)
  let rows := if 2 ≤ (x.point.drop 7).length then
      Periodic.blockRows x.chunk x.block b low tail
    else Periodic.scaled (prepareGather 20 x.page) b low tail
  ⟨rows,b.high⟩

def Endpoint.run (x : Endpoint) (col : LaneRow) (g : Prepared) (lo : List FE2)
    (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :=
  let state := (x.state lo.tail g.ctx b).get x.point lo.tail g
  lanes col lo state (if x.top then none else
    let row := if (x.point.take 7).length = 7 then
        Carry.buildRows d x.point lo.tail g.ctx x.digit x.page
      else input x.point lo.tail g.ctx g.digits
    some (row.get g pads))

private theorem runEndpoint_eq (col : LaneRow) (top : Bool) (r : List FE2) (g : Prepared)
    (lo : List FE2) (b : Periodic.Basis) (pads : Nat → Nat → FE2) (d : Carry.Shared) :
    (endpoint top r).run col g lo b pads d = physical col top r g lo b pads d := by
  cases top <;> simp only [endpoint,Endpoint.run,Endpoint.state,physical,makeState,stateRows,
    Carry.build,↓reduceIte,Bool.false_eq_true]
