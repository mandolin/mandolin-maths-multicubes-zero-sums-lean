import D6Direct566ResidualBlock0
import D6Direct566ResidualBlock1
import D6Direct566ResidualBlock2
import D6Direct566ResidualBlock3
import D6Direct566ResidualBlock4
import D6Direct566ResidualBlock5
import D6Direct566ResidualBlock6
import D6Direct566ResidualBlock7
import D6Direct566ResidualBlock8
import D6Direct566ResidualBlock9
import D6Direct566ResidualBlock10
import D6Direct566ResidualBlock11
import D6Direct566ResidualBlock12
import D6Direct566ResidualBlock13
import D6Direct566ResidualBlock14
import D6Direct566ResidualBlock15
import D6Direct566ResidualBlock16
namespace D6Direct566Checks
open D6Direct566Data D6Direct566Proofs D6DirectWeightedBasisCore
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem direct566_all (r k:Nat)(hr:r<33)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=31 ∨ r=32:=by omega
 rcases H with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
 · rw [h];exact row30 k hk
 · rw [h];exact row31 k hk
 · rw [h];exact row32 k hk
#print axioms direct566_all
end D6Direct566Checks
