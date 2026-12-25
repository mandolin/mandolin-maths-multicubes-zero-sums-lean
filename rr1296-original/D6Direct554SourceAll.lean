import D6Direct554SourceRow21
import D6Direct554SourceRow22
import D6Direct554SourceRow23
import D6Direct554SourceRow24
namespace D6Direct554SourceAll
open D6Direct554Source D6Direct554SourceChecks D6Direct554Data
set_option maxRecDepth 30000
theorem rowAt_source (r j:Nat)(hr:r<27)(hj:j<51):rowAt r j=sourceRow r j:=by
 by_cases h:r<21∨25≤r
 · exact source_old r j hr hj h
 · have H:r=21∨r=22∨r=23∨r=24:=by omega
   rcases H with H|H|H|H
   · rw [H];exact source_row21 ⟨j,hj⟩
   · rw [H];exact source_row22 ⟨j,hj⟩
   · rw [H];exact source_row23 ⟨j,hj⟩
   · rw [H];exact source_row24 ⟨j,hj⟩
#print axioms rowAt_source
end D6Direct554SourceAll
