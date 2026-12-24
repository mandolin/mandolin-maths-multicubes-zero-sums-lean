import D6Direct542SourceRow15
import D6Direct542SourceRow16
import D6Direct542SourceRow17
import D6Direct542SourceRow18
namespace D6Direct542SourceAll
open D6Direct542Source D6Direct542Data D6Direct542SourceRows
theorem rowAt_source (r j:Nat)(hr:r<21)(hj:j<45):rowAt r j=sourceRow r j:=by
 by_cases h:r<15∨19≤r
 · exact source_old r j hr hj h
 · have H:r=15∨r=16∨r=17∨r=18:=by omega
   rcases H with H|H|H|H
   · rw [H];exact source15 j hj
   · rw [H];exact source16 j hj
   · rw [H];exact source17 j hj
   · rw [H];exact source18 j hj
#print axioms rowAt_source
end D6Direct542SourceAll
