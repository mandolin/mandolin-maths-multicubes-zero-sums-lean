import Multicubes.LocalResidueCount
namespace Multicubes

def localCenter (p j : ℕ) : List ℤ :=
  if p = 2 then
    ([[-19,14,-2,16,3],[-17,13,-1,14,-3],[-9,3,9,-3,0],[7,1,-4,-4,-6]] : List (List ℤ))[j]?.getD []
  else
    ([[-235,95,-59,231,-8],[-240,112,-40,232,-16],[3,-3,-1,1,0],[-58,49,15,42,0]] : List (List ℤ))[j]?.getD []

def localPolar (a b : List ℤ) : ℤ :=
  (a.zipWith (fun x y => x^2*y) b).sum

def localSecant (m : ℤ) (a b : List ℤ) : List ℤ :=
  a.zipWith (fun x y => (localPolar a b*y-localPolar b a*x)%m) b

def localWitness (p : ℕ) (x : List ℤ) (j : ℕ)
    (eps a b c d : ℤ) : Bool :=
  let m : ℤ := if p = 2 then 8 else 3
  let A := localCenter p j
  let L := [a,-a,b,-b,0]
  let M := [c,d,-c,0,-d]
  let P := localSecant m A x
  let Q := localSecant m L P
  let W := localSecant m M Q
  let B := Q[0]!+Q[2]!
  let U := W[0]!+W[2]!
  let V := W[1]!+W[3]!
  let X := W[0]!-W[2]!
  let Y := W[1]!-W[3]!
  ([localPolar A x,localPolar L P,localPolar M Q,B].all
    (fun v => v % (p : ℤ) != 0)) &&
    ((U*V+1)%m == 0) &&
    (if p = 2 then (Y+eps*X)%4 == 2 else X%3 != 0 || Y%3 != 0)

theorem local_two_sample : localWitness 2 [0,0,0,1,7] 2 (-1) 0 1 1 5 = true := by decide
theorem local_three_sample : localWitness 3 [0,0,0,1,2] 2 1 1 1 1 2 = true := by decide

end Multicubes
