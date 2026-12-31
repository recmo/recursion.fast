import OpeningTrace76Charts

namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (Future frozenPrefix)
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit

def firstLoss (x : Fin 12582912 → Word) (data : Fin 12582912 → ByteArray)
    (R : Finset (Fin 12582912)) :=
  First.joint (domain x) (69000+2) (Domain.initial x data 69000 0 0 [] R)
    (Domain.candidates x 24837 69000 data)

def firstSeed (x : Fin 12582912 → Word) (data : Fin 12582912 → ByteArray)
    (R : Finset (Fin 12582912)) : Ordinary :=
  if h : ¬Domain.Marked x 24837 69000 80 ∧ ¬Repeats 16 x then
    fields (n := 34) _ (firstLoss x data R)
      (Domain.first_card x data _ (69000+2) (by decide) h.1 h.2)
  else skip

def laterLoss (l : Later.Stage) (x : Fin (Domain.sites l) → Word)
    (data : Fin (Domain.sites l) → ByteArray) (R : Finset (Fin (Domain.sites l))) :=
  Later.joint (domain x) (Domain.marks l+2)
    (Domain.initial x data (Domain.marks l) 0 0 [] R)
    (Domain.candidates x (Later.degree l) (Domain.marks l) data) l

def laterSeed (l : Later.Stage) (x : Fin (Domain.sites l) → Word)
    (data : Fin (Domain.sites l) → ByteArray) (R : Finset (Fin (Domain.sites l))) : Ordinary :=
  if h : ¬Domain.Marked x (Later.degree l) (Domain.marks l) (Later.bits l) ∧ ¬Repeats 16 x then
    fields (n := 29) _ (laterLoss l x data R)
      (Domain.later_card l x data _ (Domain.marks l+2) (by omega) h.1 h.2)
  else skip

def seedData (l : Layer) (pre : Log) (q : ByteArray) :=
  let root := win q (q.size-40)
  Auth.data l (frozenPrefix pre root) root

def seedAt (u : Assignment keys) (i : Fin (maskLimit u)) (pre : Log) (q : ByteArray) :
    Layer → Ordinary
  | .first => firstSeed (points u .first) (seedData .first pre q) (chart u .first i)
  | .middle => laterSeed .middle (points u .middle) (seedData .middle pre q) (chart u .middle i)
  | .last => laterSeed .last (points u .last) (seedData .last pre q) (chart u .last i)

def seedEvents (rest : Events) : Events := fun u i pre q t =>
  if t.length = seedIndex .first then seedAt u i pre q .first
  else if t.length = seedIndex .middle then seedAt u i pre q .middle
  else if t.length = seedIndex .last then seedAt u i pre q .last
  else rest u i pre q t

end
end Packed674.Opening76Domain
