import D6Direct568SourceBlock0
import D6Direct568SourceBlock1
import D6Direct568SourceBlock2
import D6Direct568SourceBlock3
import D6Direct568SourceBlock4
namespace D6Direct568SourceMapAll
open D6Direct568Data D6Direct568Source D6Direct568SourceRows
theorem rowAt_source (r j:Nat)(hr:r<15)(hj:j<39):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact source0 j hj
 · rw [H];exact source1 j hj
 · rw [H];exact source2 j hj
 · rw [H];exact source3 j hj
 · rw [H];exact source4 j hj
 · rw [H];exact source5 j hj
 · rw [H];exact source6 j hj
 · rw [H];exact source7 j hj
 · rw [H];exact source8 j hj
 · rw [H];exact source9 j hj
 · rw [H];exact source10 j hj
 · rw [H];exact source11 j hj
 · rw [H];exact source12 j hj
 · rw [H];exact source13 j hj
 · rw [H];exact source14 j hj
#print axioms rowAt_source
end D6Direct568SourceMapAll
