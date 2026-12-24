import D6Direct534Row0
import D6Direct534Row1
import D6Direct534Row2
import D6Direct534Row3
import D6Direct534Row4
import D6Direct534Row5
import D6Direct534Row6
import D6Direct534Row7
import D6Direct534Row8
import D6Direct534Row9
import D6Direct534Row10
import D6Direct534Row11
import D6Direct534Row12
import D6Direct534Row13
import D6Direct534Row14
import D6Direct534Row15
import D6Direct534Row16
import D6Direct534Row17
import D6Direct534Row18
import D6Direct534Row19
import D6Direct534Row20
import D6Direct534Row21
import D6Direct534Row22
import D6Direct534Row23
namespace D6Direct534Checks
open D6Direct534Data D6Direct534Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct534_all (r k:Nat)(hr:r<24)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · rw [h];exact row0 k hk
 · rw [h];exact row1 k hk
 · rw [h];exact row2 k hk
 · rw [h];exact row3 k hk
 · rw [h];exact row4 k hk
 · rw [h];exact row5 k hk
 · rw [h];exact row6 k hk
 · rw [h];exact row7 k hk
 · rw [h];exact row8 k hk
 · rw [h];exact row9 k hk
 · rw [h];exact row10 k hk
 · rw [h];exact row11 k hk
 · rw [h];exact row12 k hk
 · rw [h];exact row13 k hk
 · rw [h];exact row14 k hk
 · rw [h];exact row15 k hk
 · rw [h];exact row16 k hk
 · rw [h];exact row17 k hk
 · rw [h];exact row18 k hk
 · rw [h];exact row19 k hk
 · rw [h];exact row20 k hk
 · rw [h];exact row21 k hk
 · rw [h];exact row22 k hk
 · rw [h];exact row23 k hk
#print axioms direct534_all
end D6Direct534Checks