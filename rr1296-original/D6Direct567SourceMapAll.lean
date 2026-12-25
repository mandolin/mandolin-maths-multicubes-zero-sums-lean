import D6Direct567SourceBlock0
import D6Direct567SourceBlock1
import D6Direct567SourceBlock2
import D6Direct567SourceBlock3
namespace D6Direct567SourceMapAll
open D6Direct567Data D6Direct567Source D6Direct567SourceRows
theorem rowAt_source (r j:Nat)(hr:r<12)(hj:j<36):rowAt r j=sourceRow r j:=by
 have H:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11:=by omega
 rcases H with H | H | H | H | H | H | H | H | H | H | H | H
 · rw [H];exact source_row0 ⟨j,hj⟩
 · rw [H];exact source_row1 ⟨j,hj⟩
 · rw [H];exact source_row2 ⟨j,hj⟩
 · rw [H];exact source_row3 ⟨j,hj⟩
 · rw [H];exact source_row4 ⟨j,hj⟩
 · rw [H];exact source_row5 ⟨j,hj⟩
 · rw [H];exact source_row6 ⟨j,hj⟩
 · rw [H];exact source_row7 ⟨j,hj⟩
 · rw [H];exact source_row8 ⟨j,hj⟩
 · rw [H];exact source_row9 ⟨j,hj⟩
 · rw [H];exact source_row10 ⟨j,hj⟩
 · rw [H];exact source_row11 ⟨j,hj⟩
#print axioms rowAt_source
end D6Direct567SourceMapAll
