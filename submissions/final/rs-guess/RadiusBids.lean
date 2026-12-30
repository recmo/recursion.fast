/- Integer slot prices for a group of consecutive rounds. -/
namespace RadiusShorten.Grouped

structure Bid where
  count : Nat
  weight : Nat
  r : Nat
  beta : Nat
  loss : Nat
  pairLog : Nat
  missLog : Nat
  oddsLog : Nat

structure Limits where
  high : Int
  span : Int
  clip : Int

def bias : Int := 64*16777216

def Bid.miss (g : Bid) : Int := g.missLog - bias
def Bid.penalty (g : Bid) (k : Nat) := (g.loss*16777216 + k - 1) / k
def Bid.second (g : Bid) (k f : Nat) : Int :=
  (f:Int) + (g.oddsLog:Int) - bias - g.beta - g.penalty k

def prices (c : Limits) (k f : Nat) : List Bid → Int × Bool
  | [] => (0,true)
  | g::gs =>
    let tail := prices c k f gs
    let a := (f:Int) + (g.pairLog:Int) - bias + tail.1
    let first := a + ((g.count-1:Nat):Int)*g.miss
    let cb := g.second k f
    (tail.1 + (g.count:Int)*g.miss,
      tail.2 && decide (g.miss ≤ 0) && decide (a ≤ c.high) &&
      decide ((g.beta:Int)-first ≤ c.span-c.high) && decide (0 ≤ cb) && decide (cb ≤ c.clip))

def valid (c : Limits) (k f rank : Nat) (gs : List Bid) :=
  decide (c.high ≤ c.span) && decide (0 ≤ c.span) && decide (0 ≤ c.clip) &&
  decide ((rank:Int)+f ≤ bias) && (prices c k f gs).2

end RadiusShorten.Grouped

namespace RadiusShorten.Grouped

/-- The suffix debit is the negative of the signed suffix. -/
def checkPrices (hi span clip k f : Nat) : List Bid → Nat × Bool
  | [] => (0,true)
  | g::gs =>
    let tail := checkPrices hi span clip k f gs
    let a := Nat.add f g.pairLog
    let miss := Nat.sub 1073741824 g.missLog
    let s := Nat.add tail.1 (Nat.mul (Nat.sub g.count 1) miss)
    let upper := Nat.add f g.oddsLog
    let debit := Nat.add (Nat.add 1073741824 g.beta) (g.penalty k)
    (Nat.add s miss,tail.2 && Nat.blt 0 g.count && Nat.ble g.missLog 1073741824 &&
      Nat.ble a (Nat.add hi tail.1) &&
      Nat.ble (Nat.add (Nat.add g.beta hi) s) (Nat.add span a) &&
      Nat.ble debit upper && Nat.ble upper (Nat.add clip debit))

def checkLimits (c : Limits) (k f rank : Nat) (gs : List Bid) :=
  decide (0 ≤ c.high+bias) && decide (c.high ≤ c.span) &&
  decide (0 ≤ c.span) && decide (0 ≤ c.clip) && decide ((rank:Int)+f ≤ bias) &&
  (checkPrices (c.high+bias).toNat c.span.toNat c.clip.toNat k f gs).2

end RadiusShorten.Grouped
