import D6Direct547SourceRow18
import D6Direct547SourceRow19
import D6Direct547SourceRow20
import D6Direct547SourceRow21
namespace D6Direct547SourceAll
open D6Direct547Source D6Direct547SourceChecks D6Direct547Data
set_option maxRecDepth 30000
theorem rowAt_source (r j:Nat)(hr:r<24)(hj:j<48):rowAt r j=sourceRow r j:=by
 by_cases h:r<18∨22≤r
 · exact source_old r j hr hj h
 · have H:r=18∨r=19∨r=20∨r=21:=by omega
   rcases H with H|H|H|H
   · rw [H];exact source_row18 ⟨j,hj⟩
   · rw [H];exact source_row19 ⟨j,hj⟩
   · rw [H];exact source_row20 ⟨j,hj⟩
   · rw [H];exact source_row21 ⟨j,hj⟩
#print axioms rowAt_source
end D6Direct547SourceAll
