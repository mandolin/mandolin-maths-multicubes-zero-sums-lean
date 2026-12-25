import D6Direct567Row0
import D6Direct567Row1
import D6Direct567Row2
import D6Direct567Row3
import D6Direct567Row4
import D6Direct567Row5
import D6Direct567Row6
import D6Direct567Row7
import D6Direct567Row8
import D6Direct567Row9
import D6Direct567Row10
import D6Direct567Row11
namespace D6Direct567Checks
open D6Direct567Data D6Direct567Proofs D6DirectWeightedBasisCore
theorem direct567_all (r k:Nat)(hr:r<12)(hk:k<24):residual r k=zero6:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H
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
#print axioms direct567_all
end D6Direct567Checks
