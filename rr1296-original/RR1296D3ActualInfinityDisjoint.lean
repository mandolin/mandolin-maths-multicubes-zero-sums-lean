import RR1296D3ActualNumericalPointInjective
namespace RR1296D3ActualInfinityDisjoint
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3ActualInfinityAffine RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualCurveOverlapExact
open RR1296D3ActualGlobalGlueLegs RR1296D3ActualChartGlobalTwist RR1296D3TwoChartUniversal RR1296D3ActualInfinityPointPrincipal
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem infinity_point_not_open (c : K) (h : 4*c^3=1) : infinityPoint c h ∉ infinityOpen K := by
  intro H
  change infinity_t (K:=K) ∉ (numericalPoint (infinityCurvePoly (K:=K)) 0 c (infinity_point_valid c h)).asIdeal at H
  apply H
  change pointEval (infinityCurvePoly (K:=K)) 0 c (infinity_point_valid c h) (infinity_t (K:=K))=0
  rw [infinity_t,AdjoinRoot.algebraMap_eq]
  exact eval_s _ _ _ _
theorem actual_infinity_not_finite (c : K) (h : 4*c^3=1) : iChart K (infinityPoint c h) ∉ Set.range (fChart K) := by
  intro hf
  have H : iChart K (infinityPoint c h) ∈ Set.range (oChart K) := by
    rw [overlap_range_exact]
    exact ⟨hf,⟨infinityPoint c h,rfl⟩⟩
  obtain ⟨w,hw⟩ := H
  have hI : overlapInfinityLeg K w = infinityPoint c h := by
    apply (iChart K).isOpenEmbedding.injective
    exact (congrArg (fun f : overlapScheme K ⟶ actualCurve K => f w) (oChart_eq K)).trans hw
  have he := congrArg (fun f : overlapScheme K ⟶ infinityScheme K => f w) (infinityLeg_eq K)
  let v := (transition K).hom ((finiteOverlapIsoToOpen K).hom w)
  change (infinityOpen K).ι v = overlapInfinityLeg K w at he
  have hv : (infinityOpen K).ι v ∈ infinityOpen K := v.property
  rw [he,hI] at hv
  exact infinity_point_not_open c h hv
#print axioms actual_infinity_not_finite
end RR1296D3ActualInfinityDisjoint
