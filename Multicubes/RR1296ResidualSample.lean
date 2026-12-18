import Multicubes.RR1296Sample
namespace Multicubes
-- Original first and last cases of C5-Gamma4-RR1296-Certificates-PRIVATE.json.
def rrFirstR : List RRField := [7990,13188,36185,29062,75568,59533,60462,33911,10445,1]
def rrFirstZ : List RRField := [19884,97420,64976,80257,14200,28256,59912,25130,58878]
def rrLastR : List RRField := [20050,92865,87326,20951,19781,30343,79074,35890,95523,1]
def rrLastZ : List RRField := [11367,77368,6848,78160,36537,98309,64834,49829,29796]
def rrCoeff (a : List RRField) (i : ℕ) : RRField := a[i]?.getD 0
def rrMul (a b : List RRField) : List RRField :=
  (List.range (a.length+b.length-1)).map fun i =>
    ((List.range (i+1)).map fun j => rrCoeff a j * rrCoeff b (i-j)).sum
def rrReduce (r : List RRField) : ℕ → List RRField → List RRField
  | 0, a => a
  | fuel+1, a =>
    if a.length ≤ 9 then a else
      let k := a.length-10
      let c := rrCoeff a (a.length-1)
      rrReduce r fuel ((List.range (a.length-1)).map fun i =>
        rrCoeff a i - (if k ≤ i then c*rrCoeff r (i-k) else 0))
def rrCurveCheck (r z : List RRField) : Bool :=
  let a := rrMul (rrMul z z) z
  let b := (List.range a.length).map fun i =>
    4*rrCoeff a i - (if i=6 then 1 else 0) + (if i=0 then 1 else 0)
  (rrReduce r a.length b).all fun x => x == 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rr_first_residual_curve : rrCurveCheck rrFirstR rrFirstZ = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rr_last_residual_curve : rrCurveCheck rrLastR rrLastZ = true := by decide
end Multicubes
