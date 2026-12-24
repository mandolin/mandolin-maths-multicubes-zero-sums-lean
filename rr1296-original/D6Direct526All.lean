import D6Direct526Row0
import D6Direct526Row1
import D6Direct526Row2
import D6Direct526Row3
import D6Direct526Row4
import D6Direct526Row5
import D6Direct526Row6
import D6Direct526Row7
import D6Direct526Row8
import D6Direct526Row9
import D6Direct526Row10
import D6Direct526Row11
import D6Direct526Row12
import D6Direct526Row13
import D6Direct526Row14
import D6Direct526Row15
import D6Direct526Row16
import D6Direct526Row17
import D6Direct526Row18
import D6Direct526Row19
import D6Direct526Row20
namespace D6Direct526Checks
open D6Direct526Data D6Direct526Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct526_all (r k:Nat)(hr:r<21)(hk:k<24):residual r k=zero6:=by
  have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20:=by omega
  rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
#print axioms direct526_all
end D6Direct526Checks

