import Lean

/- Numeric alternative to elimination. Explicit inverse certificates are
checked by finite modular dot products. The native Matrix/ZMod transport
remains an independent adapter. -/
namespace RR1296D3Torsion149Inverse

def get (A : Array (Array Nat)) (i j : Nat) : Nat := ((A[i]?).getD #[])[j]?.getD 0

def mulEntry (A B : Array (Array Nat)) (n i j : Nat) : Nat :=
  ((List.range n).foldl (fun s k => s + get A i k * get B k j) 0) % 149

def checkLeftRow (A B : Array (Array Nat)) (n i : Nat) : Bool :=
  (List.range n).all (fun j => mulEntry B A n i j == (if i == j then 1 else 0))

def verify (A B : Array (Array Nat)) : Bool := Id.run do
  let n := A.size
  if n == 0 || B.size != n then return false
  if !(A.all (fun r => r.size == n && r.all (fun x => decide (x < 149)))) then return false
  if !(B.all (fun r => r.size == n && r.all (fun x => decide (x < 149)))) then return false
  for i in [0:n] do
    for j in [0:n] do
      let e := if i == j then 1 else 0
      if mulEntry A B n i j != e || mulEntry B A n i j != e then return false
  return true

end RR1296D3Torsion149Inverse

namespace RR1296D3Torsion149Inverse
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
def A0 : Array (Array Nat) := #[#[1,0],#[0,1]]
def B0 : Array (Array Nat) := #[#[1,0],#[0,1]]
theorem cert0_row0 : checkLeftRow A0 B0 2 0 = true := by decide +kernel
#print axioms cert0_row0
theorem cert0_row1 : checkLeftRow A0 B0 2 1 = true := by decide +kernel
#print axioms cert0_row1
def A1 : Array (Array Nat) := #[#[1,0],#[0,1]]
def B1 : Array (Array Nat) := #[#[1,0],#[0,1]]
theorem cert1_row0 : checkLeftRow A1 B1 2 0 = true := by decide +kernel
#print axioms cert1_row0
theorem cert1_row1 : checkLeftRow A1 B1 2 1 = true := by decide +kernel
#print axioms cert1_row1
def A2 : Array (Array Nat) := #[#[1,0,0,114],#[0,1,0,0],#[0,0,1,0],#[0,0,1,35]]
def B2 : Array (Array Nat) := #[#[1,0,148,1],#[0,1,0,0],#[0,0,1,0],#[0,0,17,132]]
theorem cert2_row0 : checkLeftRow A2 B2 4 0 = true := by decide +kernel
#print axioms cert2_row0
theorem cert2_row1 : checkLeftRow A2 B2 4 1 = true := by decide +kernel
#print axioms cert2_row1
theorem cert2_row2 : checkLeftRow A2 B2 4 2 = true := by decide +kernel
#print axioms cert2_row2
theorem cert2_row3 : checkLeftRow A2 B2 4 3 = true := by decide +kernel
#print axioms cert2_row3
def A3 : Array (Array Nat) := #[#[1,0,0,0],#[0,1,0,0],#[0,0,1,0],#[0,0,0,83]]
def B3 : Array (Array Nat) := #[#[1,0,0,0],#[0,1,0,0],#[0,0,1,0],#[0,0,0,79]]
theorem cert3_row0 : checkLeftRow A3 B3 4 0 = true := by decide +kernel
#print axioms cert3_row0
theorem cert3_row1 : checkLeftRow A3 B3 4 1 = true := by decide +kernel
#print axioms cert3_row1
theorem cert3_row2 : checkLeftRow A3 B3 4 2 = true := by decide +kernel
#print axioms cert3_row2
theorem cert3_row3 : checkLeftRow A3 B3 4 3 = true := by decide +kernel
#print axioms cert3_row3
def A4 : Array (Array Nat) := #[#[1,0,0,0,114,0],#[0,1,0,0,0,114],#[0,0,1,0,0,0],#[0,0,0,1,0,0],#[1,0,0,0,0,0],#[0,1,0,0,0,0]]
def B4 : Array (Array Nat) := #[#[0,0,0,0,1,0],#[0,0,0,0,0,1],#[0,0,1,0,0,0],#[0,0,0,1,0,0],#[17,0,0,0,132,0],#[0,17,0,0,0,132]]
theorem cert4_row0 : checkLeftRow A4 B4 6 0 = true := by decide +kernel
#print axioms cert4_row0
theorem cert4_row1 : checkLeftRow A4 B4 6 1 = true := by decide +kernel
#print axioms cert4_row1
theorem cert4_row2 : checkLeftRow A4 B4 6 2 = true := by decide +kernel
#print axioms cert4_row2
theorem cert4_row3 : checkLeftRow A4 B4 6 3 = true := by decide +kernel
#print axioms cert4_row3
theorem cert4_row4 : checkLeftRow A4 B4 6 4 = true := by decide +kernel
#print axioms cert4_row4
theorem cert4_row5 : checkLeftRow A4 B4 6 5 = true := by decide +kernel
#print axioms cert4_row5
def A5 : Array (Array Nat) := #[#[1,0,0,0,0,0],#[0,1,0,0,0,0],#[0,0,1,0,35,0],#[0,0,0,1,0,35],#[0,0,1,0,0,0],#[0,0,0,1,0,0]]
def B5 : Array (Array Nat) := #[#[1,0,0,0,0,0],#[0,1,0,0,0,0],#[0,0,0,0,1,0],#[0,0,0,0,0,1],#[0,0,132,0,17,0],#[0,0,0,132,0,17]]
theorem cert5_row0 : checkLeftRow A5 B5 6 0 = true := by decide +kernel
#print axioms cert5_row0
theorem cert5_row1 : checkLeftRow A5 B5 6 1 = true := by decide +kernel
#print axioms cert5_row1
theorem cert5_row2 : checkLeftRow A5 B5 6 2 = true := by decide +kernel
#print axioms cert5_row2
theorem cert5_row3 : checkLeftRow A5 B5 6 3 = true := by decide +kernel
#print axioms cert5_row3
theorem cert5_row4 : checkLeftRow A5 B5 6 4 = true := by decide +kernel
#print axioms cert5_row4
theorem cert5_row5 : checkLeftRow A5 B5 6 5 = true := by decide +kernel
#print axioms cert5_row5
def A6 : Array (Array Nat) := #[#[1,0,0,0,0,114,0,0,33],#[0,1,0,0,0,0,114,0,0],#[0,0,1,0,0,0,0,114,0],#[0,0,0,1,0,0,35,0,0],#[0,0,0,0,1,0,0,35,33],#[0,0,1,0,0,35,0,0,0],#[0,1,0,0,0,0,0,0,0],#[1,0,0,0,0,0,0,66,0],#[0,0,1,0,0,0,0,0,114]]
def B6 : Array (Array Nat) := #[#[116,0,145,0,0,116,0,34,37],#[0,0,0,0,0,0,1,0,0],#[92,0,116,0,0,92,0,57,91],#[0,1,0,1,0,0,148,0,0],#[115,0,146,0,1,115,0,34,37],#[74,0,35,0,0,57,0,75,57],#[0,17,0,0,0,0,132,0,0],#[75,0,131,0,0,75,0,74,92],#[75,0,114,0,0,75,0,74,109]]
theorem cert6_row0 : checkLeftRow A6 B6 9 0 = true := by decide +kernel
#print axioms cert6_row0
theorem cert6_row1 : checkLeftRow A6 B6 9 1 = true := by decide +kernel
#print axioms cert6_row1
theorem cert6_row2 : checkLeftRow A6 B6 9 2 = true := by decide +kernel
#print axioms cert6_row2
theorem cert6_row3 : checkLeftRow A6 B6 9 3 = true := by decide +kernel
#print axioms cert6_row3
theorem cert6_row4 : checkLeftRow A6 B6 9 4 = true := by decide +kernel
#print axioms cert6_row4
theorem cert6_row5 : checkLeftRow A6 B6 9 5 = true := by decide +kernel
#print axioms cert6_row5
theorem cert6_row6 : checkLeftRow A6 B6 9 6 = true := by decide +kernel
#print axioms cert6_row6
theorem cert6_row7 : checkLeftRow A6 B6 9 7 = true := by decide +kernel
#print axioms cert6_row7
theorem cert6_row8 : checkLeftRow A6 B6 9 8 = true := by decide +kernel
#print axioms cert6_row8
def A7 : Array (Array Nat) := #[#[1,0,0,0],#[0,1,0,0],#[0,0,1,0],#[0,0,0,1]]
def B7 : Array (Array Nat) := #[#[1,0,0,0],#[0,1,0,0],#[0,0,1,0],#[0,0,0,1]]
theorem cert7_row0 : checkLeftRow A7 B7 4 0 = true := by decide +kernel
#print axioms cert7_row0
theorem cert7_row1 : checkLeftRow A7 B7 4 1 = true := by decide +kernel
#print axioms cert7_row1
theorem cert7_row2 : checkLeftRow A7 B7 4 2 = true := by decide +kernel
#print axioms cert7_row2
theorem cert7_row3 : checkLeftRow A7 B7 4 3 = true := by decide +kernel
#print axioms cert7_row3
def A8 : Array (Array Nat) := #[#[1,0,0,0,114,0],#[0,1,0,0,0,114],#[0,0,1,0,0,0],#[1,0,0,105,0,0],#[0,0,0,0,1,0],#[0,1,0,0,0,0]]
def B8 : Array (Array Nat) := #[#[1,0,0,0,35,0],#[0,0,0,0,0,1],#[0,0,1,0,0,0],#[105,0,0,44,99,0],#[0,0,0,0,1,0],#[0,17,0,0,0,132]]
theorem cert8_row0 : checkLeftRow A8 B8 6 0 = true := by decide +kernel
#print axioms cert8_row0
theorem cert8_row1 : checkLeftRow A8 B8 6 1 = true := by decide +kernel
#print axioms cert8_row1
theorem cert8_row2 : checkLeftRow A8 B8 6 2 = true := by decide +kernel
#print axioms cert8_row2
theorem cert8_row3 : checkLeftRow A8 B8 6 3 = true := by decide +kernel
#print axioms cert8_row3
theorem cert8_row4 : checkLeftRow A8 B8 6 4 = true := by decide +kernel
#print axioms cert8_row4
theorem cert8_row5 : checkLeftRow A8 B8 6 5 = true := by decide +kernel
#print axioms cert8_row5
def A9 : Array (Array Nat) := #[#[1,0,0,105,0,0],#[0,1,0,0,0,0],#[0,0,1,0,35,0],#[0,0,0,1,0,35],#[0,0,1,0,0,0],#[0,0,0,0,0,1]]
def B9 : Array (Array Nat) := #[#[1,0,0,44,0,99],#[0,1,0,0,0,0],#[0,0,0,0,1,0],#[0,0,0,1,0,114],#[0,0,132,0,17,0],#[0,0,0,0,0,1]]
theorem cert9_row0 : checkLeftRow A9 B9 6 0 = true := by decide +kernel
#print axioms cert9_row0
theorem cert9_row1 : checkLeftRow A9 B9 6 1 = true := by decide +kernel
#print axioms cert9_row1
theorem cert9_row2 : checkLeftRow A9 B9 6 2 = true := by decide +kernel
#print axioms cert9_row2
theorem cert9_row3 : checkLeftRow A9 B9 6 3 = true := by decide +kernel
#print axioms cert9_row3
theorem cert9_row4 : checkLeftRow A9 B9 6 4 = true := by decide +kernel
#print axioms cert9_row4
theorem cert9_row5 : checkLeftRow A9 B9 6 5 = true := by decide +kernel
#print axioms cert9_row5
def A10 : Array (Array Nat) := #[#[1,0,0,0,0,114,0,0,33],#[0,1,0,0,0,0,114,0,0],#[0,0,1,0,0,0,0,114,0],#[0,0,0,1,0,0,35,0,0],#[0,0,0,0,1,0,0,35,33],#[0,0,1,0,0,35,0,0,0],#[1,0,0,105,0,0,0,0,0],#[0,0,1,0,0,0,0,0,35],#[0,0,0,0,0,1,0,0,0]]
def B10 : Array (Array Nat) := #[#[1,0,0,0,0,35,0,114,2],#[44,1,0,1,0,50,105,99,88],#[0,0,0,0,0,1,0,0,114],#[105,0,0,0,0,99,44,50,61],#[0,0,1,0,1,34,0,114,2],#[0,0,0,0,0,0,0,0,1],#[146,0,0,132,0,44,3,105,143],#[0,0,17,0,0,132,0,0,148],#[0,0,0,0,0,17,0,132,1]]
theorem cert10_row0 : checkLeftRow A10 B10 9 0 = true := by decide +kernel
#print axioms cert10_row0
theorem cert10_row1 : checkLeftRow A10 B10 9 1 = true := by decide +kernel
#print axioms cert10_row1
theorem cert10_row2 : checkLeftRow A10 B10 9 2 = true := by decide +kernel
#print axioms cert10_row2
theorem cert10_row3 : checkLeftRow A10 B10 9 3 = true := by decide +kernel
#print axioms cert10_row3
theorem cert10_row4 : checkLeftRow A10 B10 9 4 = true := by decide +kernel
#print axioms cert10_row4
theorem cert10_row5 : checkLeftRow A10 B10 9 5 = true := by decide +kernel
#print axioms cert10_row5
theorem cert10_row6 : checkLeftRow A10 B10 9 6 = true := by decide +kernel
#print axioms cert10_row6
theorem cert10_row7 : checkLeftRow A10 B10 9 7 = true := by decide +kernel
#print axioms cert10_row7
theorem cert10_row8 : checkLeftRow A10 B10 9 8 = true := by decide +kernel
#print axioms cert10_row8
def A11 : Array (Array Nat) := #[#[1,0,0,0,0,0,0,66,0],#[0,1,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,114],#[0,0,0,1,0,0,0,0,0],#[0,0,0,0,1,83,0,0,0],#[0,1,0,0,105,0,0,0,0],#[0,0,0,0,0,0,83,0,0],#[1,0,0,105,0,0,0,0,0],#[0,0,1,0,0,0,0,0,35]]
def B11 : Array (Array Nat) := #[#[0,0,0,44,0,0,0,1,0],#[0,1,0,0,0,0,0,0,0],#[0,0,75,0,0,0,0,0,75],#[0,0,0,1,0,0,0,0,0],#[0,105,0,0,0,44,0,0,0],#[0,49,0,0,79,100,0,0,0],#[0,0,0,0,0,0,79,0,0],#[70,0,0,49,0,0,0,79,0],#[0,0,83,0,0,0,0,0,66]]
theorem cert11_row0 : checkLeftRow A11 B11 9 0 = true := by decide +kernel
#print axioms cert11_row0
theorem cert11_row1 : checkLeftRow A11 B11 9 1 = true := by decide +kernel
#print axioms cert11_row1
theorem cert11_row2 : checkLeftRow A11 B11 9 2 = true := by decide +kernel
#print axioms cert11_row2
theorem cert11_row3 : checkLeftRow A11 B11 9 3 = true := by decide +kernel
#print axioms cert11_row3
theorem cert11_row4 : checkLeftRow A11 B11 9 4 = true := by decide +kernel
#print axioms cert11_row4
theorem cert11_row5 : checkLeftRow A11 B11 9 5 = true := by decide +kernel
#print axioms cert11_row5
theorem cert11_row6 : checkLeftRow A11 B11 9 6 = true := by decide +kernel
#print axioms cert11_row6
theorem cert11_row7 : checkLeftRow A11 B11 9 7 = true := by decide +kernel
#print axioms cert11_row7
theorem cert11_row8 : checkLeftRow A11 B11 9 8 = true := by decide +kernel
#print axioms cert11_row8
end RR1296D3Torsion149Inverse
