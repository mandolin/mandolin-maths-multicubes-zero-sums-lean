import D6Direct536Row0
import D6Direct536Row1
import D6Direct536Row2
import D6Direct536Row3
import D6Direct536Row4
import D6Direct536Row5
import D6Direct536Row6
import D6Direct536Row7
import D6Direct536Row8
import D6Direct536Row9
import D6Direct536Row10
import D6Direct536Row11
import D6Direct536Row12
import D6Direct536Row13
import D6Direct536Row14
import D6Direct536Row15
import D6Direct536Row16
import D6Direct536Row17
import D6Direct536Row18
import D6Direct536Row19
import D6Direct536Row20
import D6Direct536Row21
import D6Direct536Row22
import D6Direct536Row23
import D6Direct536Row24
import D6Direct536Row25
import D6Direct536Row26
namespace D6Direct536Checks
open D6Direct536Data D6Direct536Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct536_all (r k:Nat)(hr:r<27)(hk:k<24):residual r k=zero6:=by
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
#print axioms direct536_all
end D6Direct536Checks
