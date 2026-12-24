import D6Direct540NewRow13
import D6Direct540NewRow14
import D6Direct540NewRow15
import D6Direct540NewRow16
namespace D6Direct540SourceAll
open D6Direct540Source D6Direct540Data D6Direct540NewRows
theorem rowAt_source (r j:Nat)(hr:r<18)(hj:j<42):rowAt r j=sourceRow r j:=by
 by_cases h:r<13∨r=17
 · exact source_old r j hr hj h
 · have H:r=13∨r=14∨r=15∨r=16:=by omega
   rcases H with H|H|H|H
   · rw [H];exact source_new 13 j hj raw13
   · rw [H];exact source_new 14 j hj raw14
   · rw [H];exact source_new 15 j hj raw15
   · rw [H];exact source_new 16 j hj raw16
#print axioms rowAt_source
end D6Direct540SourceAll
