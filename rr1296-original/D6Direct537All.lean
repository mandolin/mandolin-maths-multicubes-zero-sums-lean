import D6Direct537Row0
import D6Direct537Row1
import D6Direct537Row2
import D6Direct537Row3
import D6Direct537Row4
import D6Direct537Row5
import D6Direct537Row6
import D6Direct537Row7
import D6Direct537Row8
import D6Direct537Row9
import D6Direct537Row10
import D6Direct537Row11
import D6Direct537Row12
import D6Direct537Row13
import D6Direct537Row14
import D6Direct537Row15
import D6Direct537Row16
import D6Direct537Row17
import D6Direct537Row18
import D6Direct537Row19
import D6Direct537Row20
import D6Direct537Row21
import D6Direct537Row22
import D6Direct537Row23
import D6Direct537Row24
import D6Direct537Row25
import D6Direct537Row26
namespace D6Direct537Checks
open D6Direct537Data D6Direct537Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct537_all (r k:Nat)(hr:r<27)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
 · rw [h];exact row24 k hk
 · rw [h];exact row25 k hk
 · rw [h];exact row26 k hk
#print axioms direct537_all
end D6Direct537Checks
