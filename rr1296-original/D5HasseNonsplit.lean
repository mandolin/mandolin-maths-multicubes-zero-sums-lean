import D5HasseFromActualPlaces
namespace D5HasseNonsplit
open Polynomial D5HasseFromActualPlaces
variable (f:Polynomial ℚ)[Fact (Irreducible f)]
local notation "F" => AdjoinRoot f

/-- Exact Hasse theorem needed only for nonsplit quadratic extensions. -/
def NonsplitHasseLaw:Prop:=∀ A B:F,A≠0→B≠0→(¬∃ j:F,j^2= -A)→
    FiniteNorms f A B→RealNorms f A B→∃ a b:F,a^2+A*b^2=B

theorem full_HasseLaw (hLaw:NonsplitHasseLaw f):HasseNormLaw f:=by
  intro A B hA hB hFin hReal
  by_cases H:∃ j:F,j^2= -A
  · obtain ⟨j,hj⟩:=H
    have hj0:j≠0:=by intro E;rw [E,zero_pow (by decide:2≠0)] at hj;exact hA (neg_eq_zero.mp hj.symm)
    exact D5RealNormPairs.split_scalar_norm A j B (by norm_num) hj hj0
  · exact hLaw A B hA hB H hFin hReal
#print axioms full_HasseLaw
end D5HasseNonsplit
