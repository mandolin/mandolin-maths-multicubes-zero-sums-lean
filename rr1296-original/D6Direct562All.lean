import D6Direct562ResidualBlock0
import D6Direct562ResidualBlock1
import D6Direct562ResidualBlock2
import D6Direct562ResidualBlock3
import D6Direct562ResidualBlock4
import D6Direct562ResidualBlock5
import D6Direct562ResidualBlock6
import D6Direct562ResidualBlock7
import D6Direct562ResidualBlock8
import D6Direct562ResidualBlock9
import D6Direct562ResidualBlock10
import D6Direct562ResidualBlock11
import D6Direct562ResidualBlock12
import D6Direct562ResidualBlock13
import D6Direct562ResidualBlock14
namespace D6Direct562Checks
open D6Direct562Data D6Direct562Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct562_all (r k:Nat)(hr:r<30)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
 · rw [h];exact row27 k hk
 · rw [h];exact row28 k hk
 · rw [h];exact row29 k hk
#print axioms direct562_all
end D6Direct562Checks
