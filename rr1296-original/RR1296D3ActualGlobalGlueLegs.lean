import RR1296D3ActualChartGlobalTwist
namespace RR1296D3ActualGlobalGlueLegs
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv
open RR1296D3RealSchemeGlue RR1296D3TwoChartUniversal RR1296D3ActualChartGlobalTwist
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def finiteOverlapIsoToOpen : overlapScheme K ≅ (finiteOpen K).toScheme :=
 (Scheme.Spec.mapIso ((actualOverlapRingEquiv (K:=K)).toCommRingCatIso.op)).trans (finiteOpenIso K).symm
theorem finiteLeg_eq :
  (finiteOverlapIsoToOpen K).hom ≫ glueLeg K false = overlapFiniteLeg K := by
  change _ ≫ (finiteOpen K).ι = _
  unfold finiteOverlapIsoToOpen
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  have H := basicOpenIsoSpecAway_hom_SpecMap (R:=CommRingCat.of (ActualAffine K)) (finite_s (K:=K))
  change (finiteOpenIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (ActualAffine K) (FiniteOverlap K))) = (finiteOpen K).ι at H
  rw [←H]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  change Spec.map (CommRingCat.ofHom (overlapForward (K:=K))) ≫ Spec.map (CommRingCat.ofHom (algebraMap (ActualAffine K) (FiniteOverlap K))) = _
  rw [←Spec.map_comp]
  unfold overlapFiniteLeg
  have Hc : CommRingCat.ofHom (algebraMap (ActualAffine K) (FiniteOverlap K)) ≫ CommRingCat.ofHom (overlapForward (K:=K)) = CommRingCat.ofHom (AtoB (K:=K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) x)=AtoB x
    unfold overlapForward
    rw [IsLocalization.Away.lift_eq]
  rw [Hc]
theorem infinityLeg_eq :
  (finiteOverlapIsoToOpen K).hom ≫ glueLeg K true = overlapInfinityLeg K := by
  change _ ≫ ((transition K).hom ≫ (infinityOpen K).ι) = _
  unfold finiteOverlapIsoToOpen transition
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc]
  have H := basicOpenIsoSpecAway_hom_SpecMap (R:=CommRingCat.of (InfinityAffine K)) (infinity_t (K:=K))
  change (infinityOpenIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (InfinityAffine K) (InfinityOverlap K)))=(infinityOpen K).ι at H
  rw [←H]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  change Spec.map (CommRingCat.ofHom ((actualOverlapRingEquiv (K:=K)) : FiniteOverlap K →+* InfinityOverlap K)) ≫ Spec.map (CommRingCat.ofHom ((actualOverlapRingEquiv (K:=K)).symm : InfinityOverlap K →+* FiniteOverlap K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap (InfinityAffine K) (InfinityOverlap K))) = overlapInfinityLeg K
  rw [←Spec.map_comp_assoc]
  have Hc : CommRingCat.ofHom ((actualOverlapRingEquiv (K:=K)).symm : InfinityOverlap K →+* FiniteOverlap K) ≫ CommRingCat.ofHom ((actualOverlapRingEquiv (K:=K)) : FiniteOverlap K →+* InfinityOverlap K) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change actualOverlapRingEquiv (actualOverlapRingEquiv.symm x)=x
    exact (actualOverlapRingEquiv (K:=K)).apply_symm_apply x
  rw [Hc]
  simp [overlapInfinityLeg]
theorem actual_overlap_glue :
  overlapFiniteLeg K ≫ actualCurveChart K false = overlapInfinityLeg K ≫ actualCurveChart K true := by
  rw [←finiteLeg_eq,←infinityLeg_eq,Category.assoc,Category.assoc,actualCurve_glue]
#print axioms actual_overlap_glue
end RR1296D3ActualGlobalGlueLegs




