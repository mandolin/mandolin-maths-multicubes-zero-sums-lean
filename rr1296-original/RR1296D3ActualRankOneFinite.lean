import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import RR1296D3ActualLocalRestrictionIso
import RR1296D3KernelProjectionFiniteIso
namespace RR1296D3ActualRankOneFinite
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3SchemeModuleUnit RR1296D3ActualTwistedSheaf RR1296D3ActualLocalRestrictionIso
open RR1296D3ActualChartGlobalTwist RR1296D3RealSchemeGlue
open RR1296D3KernelProjectionFiniteIso
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
theorem finiteProjection_app_iso (n : Nat) (U : (actualCurve K).Opens)
    (h : U ≤ (fChart K).opensRange) : IsIso ((finiteProjection K n).app U) := by
  let Q := (CategoryTheory.evaluation (actualCurve K).Opensᵒᵖ Ab).obj (op U)
  let E := Scheme.Modules.toPresheaf (actualCurve K) ⋙ Q
  letI : E.Additive := ⟨by intros; rfl⟩
  letI hQ : PreservesFiniteLimits Q := by
    constructor
    intro J _ _
    dsimp [Q]
    exact evaluation_preservesLimitsOfShape _
  letI : PreservesFiniteLimits E := by
    change PreservesFiniteLimits (Scheme.Modules.toPresheaf (actualCurve K) ⋙ Q)
    exact comp_preservesFiniteLimits _ _
  haveI H : IsIso (E.map (iRes K)) := iRes_app_iso K U h
  exact map_first_isIso E (fRes K ≫ (twistIso K n).hom) (iRes K)
theorem finiteProjection_restrict_iso (n : Nat) :
    IsIso ((Scheme.Modules.restrictFunctor (fChart K)).map (finiteProjection K n)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso ((finiteProjection K n).app ((fChart K) ''ᵁ U))
  exact finiteProjection_app_iso K n _ ((fChart K).image_le_opensRange U)
noncomputable def actualTwistedSheafFiniteTrivialization (n : Nat) :
    (actualTwistedSheaf K n).restrict (fChart K) ≅ O (finiteScheme K) := by
  letI := finiteProjection_restrict_iso K n
  exact asIso ((Scheme.Modules.restrictFunctor (fChart K)).map (finiteProjection K n)) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso (fChart K)).app (O (finiteScheme K))
#print axioms actualTwistedSheafFiniteTrivialization
end RR1296D3ActualRankOneFinite

