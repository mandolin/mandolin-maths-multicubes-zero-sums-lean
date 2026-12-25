import D6Direct564SourceNew11
import D6Direct564SourceNew12
namespace D6Direct564SourceAll
open D6Direct564Data D6Direct564Source D6Direct564SourceRows
theorem rowAt_source (r j:Nat)(hr:r<30)(hj:j<54):rowAt r j=sourceRow r j:=by
 by_cases h:r=11
 · subst r;exact source11 j hj
 · by_cases hh:r=12
   · subst r;exact source12 j hj
   · exact source_old r j hr hj ⟨h,hh⟩
#print axioms rowAt_source
end D6Direct564SourceAll
