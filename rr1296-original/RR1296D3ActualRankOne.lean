import RR1296D3ActualRankOneFinite
import RR1296D3ActualRankOneInfinity
namespace RR1296D3ActualRankOne
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3RealSchemeGlue RR1296D3SchemeModuleUnit RR1296D3ActualTwistedSheaf
open RR1296D3ActualCurveOverlapExact RR1296D3ActualRankOneFinite RR1296D3ActualRankOneInfinity
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
instance (b : Bool) : IsOpenImmersion (actualCurveChart K b) := by
  cases b
  · change IsOpenImmersion (fChart K)
    infer_instance
  · change IsOpenImmersion (iChart K)
    infer_instance
noncomputable def actualTwistedSheafChartTrivialization (n : Nat) (b : Bool) :
    (actualTwistedSheaf K n).restrict (actualCurveChart K b) ≅ O (chartScheme K b) := by
  cases b
  · exact actualTwistedSheafFiniteTrivialization K n
  · exact actualTwistedSheafInfinityTrivialization K n
theorem actualTwistedSheaf_locally_rank_one (n : Nat) (x : actualCurve K) :
    ∃ b : Bool, x ∈ Set.range (actualCurveChart K b) ∧
      Nonempty ((actualTwistedSheaf K n).restrict (actualCurveChart K b) ≅ O (chartScheme K b)) := by
  have H : x ∈ Set.range (fChart K) ∪ Set.range (iChart K) := by rw [chart_ranges_cover]; trivial
  rcases H with H | H
  · exact ⟨false,H,⟨actualTwistedSheafChartTrivialization K n false⟩⟩
  · exact ⟨true,H,⟨actualTwistedSheafChartTrivialization K n true⟩⟩
#print axioms actualTwistedSheaf_locally_rank_one
end RR1296D3ActualRankOne
