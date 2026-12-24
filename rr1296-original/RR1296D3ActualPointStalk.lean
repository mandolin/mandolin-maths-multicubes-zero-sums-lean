import RR1296D3ActualRankOne
import RR1296D3ActualFinitePointPrincipal
import RR1296D3ActualInfinityPointPrincipal
namespace RR1296D3ActualPointStalk
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3AffinePointLocalRing RR1296D3ActualFinitePointPrincipal RR1296D3ActualInfinityPointPrincipal
universe u
variable {K : Type u} [Field K] [CharZero K]
local notation "P" => actualCurvePoly (K:=K)
local notation "Q" => infinityCurvePoly (K:=K)
noncomputable def numericalPoint (p : Polynomial (Polynomial K)) (a c : K) (h : p.eval₂ (evalRingHom a) c=0) : PrimeSpectrum (AdjoinRoot p) :=
  ⟨pointPrime p a c h, inferInstance⟩
noncomputable def finitePoint (a c : K) (h : 4*c^3=a^6-1) : finiteScheme K :=
  numericalPoint P a c (finite_point_valid a c h)
noncomputable def infinityPoint (c : K) (h : 4*c^3=1) : infinityScheme K :=
  numericalPoint Q 0 c (infinity_point_valid c h)
noncomputable def finitePointStalkIso (a c : K) (h : 4*c^3=a^6-1) :
    (actualCurve K).presheaf.stalk (fChart K (finitePoint a c h)) ≅ CommRingCat.of (PointLocal P a c (finite_point_valid a c h)) :=
  asIso ((fChart K).stalkMap (finitePoint a c h)) ≪≫ Spec.stalkIso _ (finitePoint a c h)
noncomputable def infinityPointStalkIso (c : K) (h : 4*c^3=1) :
    (actualCurve K).presheaf.stalk (iChart K (infinityPoint c h)) ≅ CommRingCat.of (PointLocal Q 0 c (infinity_point_valid c h)) :=
  asIso ((iChart K).stalkMap (infinityPoint c h)) ≪≫ Spec.stalkIso _ (infinityPoint c h)
#print axioms finitePointStalkIso
#print axioms infinityPointStalkIso
end RR1296D3ActualPointStalk
