import D6Direct572SourceBlock0
import D6Direct572SourceBlock1
import D6Direct572SourceBlock2
import D6Direct572SourceBlock3
import D6Direct572SourceBlock4
import D6Direct572SourceBlock5
namespace D6Direct572SourceMapAll
open D6Direct572Data D6Direct572Source D6Direct572SourceRows
theorem rowAt_source (r j:Nat)(hr:r<18)(hj:j<42):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
 · rw [H];exact source15 j hj
 · rw [H];exact source16 j hj
 · rw [H];exact source17 j hj
#print axioms rowAt_source
end D6Direct572SourceMapAll
