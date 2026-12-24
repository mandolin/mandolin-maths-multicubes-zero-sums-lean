import RR1296D3ActualGluedSectionUnique
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Gluing
namespace RR1296D3RealSchemeGlue
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3TwoChartUniversal RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv
open AlgebraicGeometry CategoryTheory Opposite Limits
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def finiteScheme : Scheme.{u} := Spec (CommRingCat.of (ActualAffine K))
noncomputable def infinityScheme : Scheme.{u} := Spec (CommRingCat.of (InfinityAffine K))
noncomputable def finiteOpen : (finiteScheme K).Opens := PrimeSpectrum.basicOpen (finite_s (K:=K))
noncomputable def infinityOpen : (infinityScheme K).Opens := PrimeSpectrum.basicOpen (infinity_t (K:=K))
noncomputable def finiteOpenIso : (finiteOpen K).toScheme ≅ Spec (CommRingCat.of (FiniteOverlap K)) :=
  basicOpenIsoSpecAway (R:=CommRingCat.of (ActualAffine K)) finite_s
noncomputable def infinityOpenIso : (infinityOpen K).toScheme ≅ Spec (CommRingCat.of (InfinityOverlap K)) :=
  basicOpenIsoSpecAway (R:=CommRingCat.of (InfinityAffine K)) infinity_t
noncomputable def transition : (finiteOpen K).toScheme ≅ (infinityOpen K).toScheme :=
  (finiteOpenIso K).trans ((Scheme.Spec.mapIso ((actualOverlapRingEquiv (K:=K)).toCommRingCatIso.op.symm)).trans (infinityOpenIso K).symm)
noncomputable def chartScheme (b : Bool) : Scheme.{u} := if b then infinityScheme K else finiteScheme K
noncomputable def glueLeg (b : Bool) :
    (finiteOpen K).toScheme ⟶ chartScheme K b := by
  cases b
  · exact (finiteOpen K).ι
  · exact (transition K).hom ≫ (infinityOpen K).ι
instance (b : Bool) : IsOpenImmersion (glueLeg K b) := by
  cases b
  · change IsOpenImmersion ((finiteOpen K).ι)
    infer_instance
  · change IsOpenImmersion ((transition K).hom ≫ (infinityOpen K).ι)
    infer_instance
noncomputable def actualCurveDiagram : WidePushoutShape Bool ⥤ Scheme.{u} :=
  WidePushoutShape.wideSpan (finiteOpen K).toScheme (chartScheme K) (glueLeg K)
instance {i j : WidePushoutShape Bool} (f : i ⟶ j) : IsOpenImmersion ((actualCurveDiagram K).map f) := by
  cases f
  · change IsOpenImmersion (𝟙 ((actualCurveDiagram K).obj _))
    infer_instance
  · change IsOpenImmersion (glueLeg K _)
    infer_instance
noncomputable def actualCurve : Scheme.{u} := colimit (actualCurveDiagram K)
noncomputable def actualCurveCover : (actualCurve K).OpenCover :=
  Scheme.IsLocallyDirected.openCover (actualCurveDiagram K)
noncomputable def actualCurveChart (b : Bool) : chartScheme K b ⟶ actualCurve K :=
  colimit.ι (actualCurveDiagram K) (some b)
theorem actualCurve_glue :
    glueLeg K false ≫ actualCurveChart K false = glueLeg K true ≫ actualCurveChart K true := by
  exact (colimit.w (actualCurveDiagram K) (WidePushoutShape.Hom.init false)).trans
    (colimit.w (actualCurveDiagram K) (WidePushoutShape.Hom.init true)).symm
#print axioms transition
#print axioms actualCurveCover
#print axioms actualCurve_glue
end RR1296D3RealSchemeGlue

