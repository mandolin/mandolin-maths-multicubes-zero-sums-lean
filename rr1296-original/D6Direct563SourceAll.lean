import D6Direct563SourceNew10
namespace D6Direct563SourceAll
open D6Direct563Data D6Direct563Source D6Direct563SourceRows
theorem rowAt_source (r j:Nat)(hr:r<30)(hj:j<54):rowAt r j=sourceRow r j:=by
 by_cases h:r=10
 · subst r;exact source10 j hj
 · exact source_old r j hr hj h
#print axioms rowAt_source
end D6Direct563SourceAll
