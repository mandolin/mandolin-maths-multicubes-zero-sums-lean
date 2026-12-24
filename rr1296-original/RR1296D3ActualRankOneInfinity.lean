import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import RR1296D3ActualLocalRestrictionIso
import RR1296D3KernelProjectionFiniteSecondIso
namespace RR1296D3ActualRankOneInfinity
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3SchemeModuleUnit RR1296D3ActualTwistedSheaf RR1296D3ActualLocalRestrictionIso
open RR1296D3ActualChartGlobalTwist RR1296D3RealSchemeGlue
open RR1296D3KernelProjectionFiniteIso RR1296D3KernelProjectionFiniteSecondIso
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable (K : Type u) [Field K] [CharZero K]
theorem infinityProjection_app_iso (n : Nat) (U : (actualCurve K).Opens)
    (h : U ≤ (iChart K).opensRange) : IsIso ((infinityProjection K n).app U) := by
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
  haveI Hf : IsIso (E.map (fRes K)) := fRes_app_iso K U h
  haveI H : IsIso (E.map (fRes K ≫ (twistIso K n).hom)) := by rw [Functor.map_comp]; infer_instance
  exact map_second_isIso E (fRes K ≫ (twistIso K n).hom) (iRes K)
theorem infinityProjection_restrict_iso (n : Nat) :
    IsIso ((Scheme.Modules.restrictFunctor (iChart K)).map (infinityProjection K n)) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso ((infinityProjection K n).app ((iChart K) ''ᵁ U))
  exact infinityProjection_app_iso K n _ ((iChart K).image_le_opensRange U)
noncomputable def actualTwistedSheafInfinityTrivialization (n : Nat) :
    (actualTwistedSheaf K n).restrict (iChart K) ≅ O (infinityScheme K) := by
  letI := infinityProjection_restrict_iso K n
  exact asIso ((Scheme.Modules.restrictFunctor (iChart K)).map (infinityProjection K n)) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso (iChart K)).app (O (infinityScheme K))
#print axioms actualTwistedSheafInfinityTrivialization
end RR1296D3ActualRankOneInfinity

