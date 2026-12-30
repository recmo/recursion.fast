import Matrix
open Lvm6 Lvm6.Whir Lvm6.Inner4Ary Packed674.Unified
open LeanVM.Parameters LeanVM.Protocol.Whir
namespace Trial
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

-- The two admission inequalities before the ladder concern the same 128
-- stacked claims and 17-bit grinding as the 7/6 control.
def admissible (c : Config) (a d b A m D B : Nat) : Bool :=
  let p := [(15,c.h0-15,7,a,List.replicate 7 (512,d,b)),
    (c.low,c.h-c.low,c.r,A,List.replicate c.r (m,D,B))]
  let n := 2^c.h
  let L := Lvm6.Params17B.jl n (A-c.r) (c.nf-1)
  let query := fun h u q g => decide (2048*(u-1)^q*2^128 ≤ 1895*2^g*(2^h)^q)
  levelCheckB p 0 foldNeedInner4 && levelCheckB p 1 foldNeedInner4 &&
    decide (2^c.h0 * 32774 < (a-7)^2) &&
    decide (Lvm6.Params17B.jl (2^c.h0) (a-7) 32774 ≤ 708) &&
    decide (708 * 131 ≤ 121280) &&
    decide (2048*foldNeedInner4 ≤ 1895*2^16) &&
    decide (n*(c.nf-1) < (A-c.r)^2) &&
    decide (2048*(L*(L-1)/2)*15^2 ≤ 1895*2^128) &&
    decide (2048*(c.a+2)*L ≤ 1895*2^16) &&
    query c.h0 a c.a c.ga && query c.h A c.b c.gb &&
    Shape4.fsLenOK4W c.shape.levels headerBytes (items c.shape)
end Trial
