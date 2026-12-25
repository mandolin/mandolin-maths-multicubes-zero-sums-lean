import D6Direct568Row0
import D6Direct568Row1
import D6Direct568Row2
import D6Direct568Row3
import D6Direct568Row4
import D6Direct568Row5
import D6Direct568Row6
import D6Direct568Row7
import D6Direct568Row8
import D6Direct568Row9
import D6Direct568Row10
import D6Direct568Row11
import D6Direct568Row12
import D6Direct568Row13
import D6Direct568Row14
namespace D6Direct568Checks
open D6Direct568Data D6Direct568Proofs D6DirectWeightedBasisCore
theorem direct568_all (r k:Nat)(hr:r<15)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
#print axioms direct568_all
end D6Direct568Checks
