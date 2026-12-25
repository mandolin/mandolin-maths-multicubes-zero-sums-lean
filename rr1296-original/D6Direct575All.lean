import D6Direct575ResidualBlock0
import D6Direct575ResidualBlock1
import D6Direct575ResidualBlock2
import D6Direct575ResidualBlock3
import D6Direct575ResidualBlock4
import D6Direct575ResidualBlock5
namespace D6Direct575Checks
open D6Direct575Data D6Direct575Proofs D6DirectWeightedBasisCore
theorem direct575_all (r k:Nat)(hr:r<18)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact row0 k hk
 · rw [H];exact row1 k hk
 · rw [H];exact row2 k hk
 · rw [H];exact row3 k hk
 · rw [H];exact row4 k hk
 · rw [H];exact row5 k hk
 · rw [H];exact row6 k hk
 · rw [H];exact row7 k hk
 · rw [H];exact row8 k hk
 · rw [H];exact row9 k hk
 · rw [H];exact row10 k hk
 · rw [H];exact row11 k hk
 · rw [H];exact row12 k hk
 · rw [H];exact row13 k hk
 · rw [H];exact row14 k hk
 · rw [H];exact row15 k hk
 · rw [H];exact row16 k hk
 · rw [H];exact row17 k hk
#print axioms direct575_all
end D6Direct575Checks
