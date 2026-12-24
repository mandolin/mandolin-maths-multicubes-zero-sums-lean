import RR1296D3ActualTwistedSheaf
namespace RR1296D3ActualCurveOverlapExact
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3RealSchemeGlue RR1296D3ActualGlobalGlueLegs RR1296D3ActualChartGlobalTwist RR1296D3ActualTwistedSheaf
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
theorem iso_inv_point {X Y : Scheme.{u}} (e : X ≅ Y) (w : Y) : e.hom (e.inv w)=w := by
  have h := congrArg (fun f : Y ⟶ Y => f w) (Iso.inv_hom_id e)
  exact h
variable (K : Type u) [Field K] [CharZero K]
instance : IsOpenImmersion (fChart K) := by
  unfold fChart actualCurveChart
  infer_instance
instance : IsOpenImmersion (iChart K) := by
  unfold iChart actualCurveChart
  infer_instance
instance : IsOpenImmersion (overlapFiniteLeg K) := by rw [←finiteLeg_eq]; infer_instance
instance : IsOpenImmersion (overlapInfinityLeg K) := by rw [←infinityLeg_eq]; infer_instance
instance : IsOpenImmersion (oChart K) := by unfold oChart; infer_instance
theorem overlap_range_exact :
    Set.range (oChart K) = Set.range (fChart K) ∩ Set.range (iChart K) := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    constructor
    · exact ⟨overlapFiniteLeg K w,rfl⟩
    · exact ⟨overlapInfinityLeg K w, congrArg (fun f : overlapScheme K ⟶ actualCurve K => f w) (oChart_eq K)⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have H : colimit.ι (actualCurveDiagram K) (some false) a=colimit.ι (actualCurveDiagram K) (some true) b := ha.trans hb.symm
    obtain ⟨j,f,g,w,hw1,hw2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (actualCurveDiagram K)).mp H
    cases j with
    | none =>
      refine ⟨(finiteOverlapIsoToOpen K).inv w,?_⟩
      have hf : f=WidePushoutShape.Hom.init false := Subsingleton.elim _ _
      subst f
      have hom : (finiteOverlapIsoToOpen K).hom ((finiteOverlapIsoToOpen K).inv w)=w := by
        exact iso_inv_point (finiteOverlapIsoToOpen K) w
      change fChart K (overlapFiniteLeg K ((finiteOverlapIsoToOpen K).inv w))=v
      have hf' := congrArg (fun h : overlapScheme K ⟶ finiteScheme K => h ((finiteOverlapIsoToOpen K).inv w)) (finiteLeg_eq K)
      change (glueLeg K false) ((finiteOverlapIsoToOpen K).hom ((finiteOverlapIsoToOpen K).inv w)) = _ at hf'
      rw [hom] at hf'
      rw [←hf']
      exact congrArg (fChart K) hw1 |>.trans ha
    | some j =>
      cases f
      cases g
theorem chart_ranges_cover : Set.range (fChart K) ∪ Set.range (iChart K) = Set.univ := by
  ext v
  constructor
  · intro; trivial
  · intro
    obtain ⟨j,w,hw⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (actualCurveDiagram K) v
    cases j with
    | none =>
      left
      refine ⟨glueLeg K false w,?_⟩
      have H := colimit.w (actualCurveDiagram K) (WidePushoutShape.Hom.init false)
      exact (congrArg (fun h : (finiteOpen K).toScheme ⟶ actualCurve K => h w) H).trans hw
    | some j =>
      cases j
      · left; exact ⟨w,hw⟩
      · right; exact ⟨w,hw⟩
#print axioms overlap_range_exact
#print axioms chart_ranges_cover
end RR1296D3ActualCurveOverlapExact



