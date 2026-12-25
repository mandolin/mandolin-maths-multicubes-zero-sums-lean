import D6Direct549SourceRow17
import D6Direct549SourceRow18
import D6Direct549SourceRow19
import D6Direct549SourceRow20
namespace D6Direct549SourceAll
open D6Direct549Source D6Direct549SourceChecks D6Direct549Data
set_option maxRecDepth 30000
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 by_cases h:r<17
 · exact source_old r j hr hj h
 · have H:r=17∨r=18∨r=19∨r=20:=by omega
   rcases H with H|H|H|H
   · rw [H];exact source_row17 ⟨j,hj⟩
   · rw [H];exact source_row18 ⟨j,hj⟩
   · rw [H];exact source_row19 ⟨j,hj⟩
   · rw [H];exact source_row20 ⟨j,hj⟩
#print axioms rowAt_source
end D6Direct549SourceAll
