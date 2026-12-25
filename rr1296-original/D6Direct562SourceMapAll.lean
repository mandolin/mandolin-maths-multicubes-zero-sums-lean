import D6Direct562SourceBlock0
import D6Direct562SourceBlock1
import D6Direct562SourceBlock2
import D6Direct562SourceBlock3
import D6Direct562SourceBlock4
import D6Direct562SourceBlock5
import D6Direct562SourceBlock6
import D6Direct562SourceBlock7
import D6Direct562SourceBlock8
import D6Direct562SourceBlock9
namespace D6Direct562SourceMapAll
open D6Direct562Data D6Direct562Source D6Direct562SourceRows
theorem rowAt_source (r j:Nat)(hr:r<30)(hj:j<54):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=19 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=27 ∨ r=28 ∨ r=29:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H | H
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
 · rw [H];exact source18 j hj
 · rw [H];exact source19 j hj
 · rw [H];exact source20 j hj
 · rw [H];exact source21 j hj
 · rw [H];exact source22 j hj
 · rw [H];exact source23 j hj
 · rw [H];exact source24 j hj
 · rw [H];exact source25 j hj
 · rw [H];exact source26 j hj
 · rw [H];exact source27 j hj
 · rw [H];exact source28 j hj
 · rw [H];exact source29 j hj
#print axioms rowAt_source
end D6Direct562SourceMapAll
