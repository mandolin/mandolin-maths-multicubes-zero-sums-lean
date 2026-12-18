import Multicubes.RR1296ResidualBatch1
namespace Multicubes
def rrQuotCheck (r z q : List RRField) : Bool :=
  let a := rrMul (rrMul z z) z
  let b := rrMul r q
  (List.range (max 7 (max a.length b.length))).all fun i =>
    (4*rrCoeff a i - (if i=6 then 1 else 0) + (if i=0 then 1 else 0)) == rrCoeff b i
def rrFirstQ : List RRField := [93750,43142,65657,22699,25727,92700,65387,3873,18693,68278,27219,53804,35172,82855,44976,67724]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rr_first_quotient : rrQuotCheck rrFirstR rrFirstZ rrFirstQ = true := by decide
end Multicubes
