import RR1296D3ActualTwistedSheaf
namespace RR1296D3ActualCurveBaseField
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv
open RR1296D3TwoChartUniversal RR1296D3RealSchemeGlue RR1296D3ActualChartGlobalTwist RR1296D3ActualGlobalGlueLegs
open RR1296D3ActualTwistedSheaf
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def finiteBase : finiteScheme K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (ActualAffine K)))
noncomputable def infinityBase : infinityScheme K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (InfinityAffine K)))
noncomputable def overlapBase : overlapScheme K ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (InfinityOverlap K)))
theorem finiteBase_overlap : overlapFiniteLeg K ≫ finiteBase K=overlapBase K := by
  unfold overlapFiniteLeg finiteBase overlapBase
  rw [←Spec.map_comp]
  have H : CommRingCat.ofHom (algebraMap K (ActualAffine K)) ≫ CommRingCat.ofHom (AtoB (K:=K)) =
      CommRingCat.ofHom (algebraMap K (InfinityOverlap K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change AtoB (algebraMap K (ActualAffine K) x)=algebraMap K (InfinityOverlap K) x
    exact finiteMap_const _ _ _ _
  rw [H]
theorem infinityBase_overlap : overlapInfinityLeg K ≫ infinityBase K=overlapBase K := by
  unfold overlapInfinityLeg infinityBase overlapBase
  rw [←Spec.map_comp]
  have H : CommRingCat.ofHom (algebraMap K (InfinityAffine K)) ≫ CommRingCat.ofHom (algebraMap (InfinityAffine K) (InfinityOverlap K)) =
      CommRingCat.ofHom (algebraMap K (InfinityOverlap K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (IsScalarTower.algebraMap_apply K (InfinityAffine K) (InfinityOverlap K) x).symm
  rw [H]
noncomputable def chartBase (b : Bool) : chartScheme K b ⟶ Spec (CommRingCat.of K) := by
  cases b
  · exact finiteBase K
  · exact infinityBase K
noncomputable def centerBase : (finiteOpen K).toScheme ⟶ Spec (CommRingCat.of K) :=
  (finiteOverlapIsoToOpen K).inv ≫ overlapBase K
theorem centerBase_eq (b:Bool) : glueLeg K b ≫ chartBase K b = centerBase K := by
  apply (cancel_epi (finiteOverlapIsoToOpen K).hom).mp
  simp only [←Category.assoc,centerBase,Iso.hom_inv_id,Category.id_comp]
  cases b
  · rw [finiteLeg_eq]
    exact finiteBase_overlap K
  · rw [infinityLeg_eq]
    exact infinityBase_overlap K
noncomputable def baseCocone : Cocone (actualCurveDiagram K) :=
  WidePushoutShape.mkCocone (F:=actualCurveDiagram K) (centerBase K) (chartBase K) (fun b => centerBase_eq K b)
noncomputable def curveBase : actualCurve K ⟶ Spec (CommRingCat.of K) :=
  colimit.desc _ (baseCocone K)
theorem curveBase_chart (b:Bool) : actualCurveChart K b ≫ curveBase K=chartBase K b :=
  colimit.ι_desc (baseCocone K) (some b : WidePushoutShape Bool)
noncomputable def curveConstants : K →+* Γ(actualCurve K,⊤) :=
  (curveBase K).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
theorem finiteConstants (c:K) :
    finiteGlobalEquiv K ((fChart K).appTop (curveConstants K c))=algebraMap K (ActualAffine K) c := by
  have H := congrArg Scheme.Hom.appTop (curveBase_chart K false)
  change (curveBase K).appTop ≫ (fChart K).appTop=(finiteBase K).appTop at H
  have h := congrArg (fun f : Γ(Spec (CommRingCat.of K),⊤) ⟶ Γ(finiteScheme K,⊤) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) H
  change (fChart K).appTop (curveConstants K c) = _ at h
  rw [h]
  exact congrArg (fun f : Γ(Spec (CommRingCat.of K),⊤) ⟶ CommRingCat.of (ActualAffine K) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (ActualAffine K)))) |>.trans (by simp)
theorem infinityConstants (c:K) :
    infinityGlobalEquiv K ((iChart K).appTop (curveConstants K c))=algebraMap K (InfinityAffine K) c := by
  have H := congrArg Scheme.Hom.appTop (curveBase_chart K true)
  change (curveBase K).appTop ≫ (iChart K).appTop=(infinityBase K).appTop at H
  have h := congrArg (fun f : Γ(Spec (CommRingCat.of K),⊤) ⟶ Γ(infinityScheme K,⊤) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) H
  change (iChart K).appTop (curveConstants K c) = _ at h
  rw [h]
  exact congrArg (fun f : Γ(Spec (CommRingCat.of K),⊤) ⟶ CommRingCat.of (InfinityAffine K) =>
    f ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap K (InfinityAffine K)))) |>.trans (by simp)
#print axioms curveBase
#print axioms finiteConstants
#print axioms infinityConstants
end RR1296D3ActualCurveBaseField

