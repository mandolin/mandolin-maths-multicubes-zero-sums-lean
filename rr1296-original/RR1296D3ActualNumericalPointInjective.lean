import RR1296D3ActualDegreeNineDivisor
namespace RR1296D3ActualNumericalPointInjective
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualCurveOverlapExact
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
theorem numericalPoint_coords {p : Polynomial (Polynomial K)} {a c a' c' : K}
    {h : p.eval₂ (evalRingHom a) c=0} {h' : p.eval₂ (evalRingHom a') c'=0}
    (H : numericalPoint p a c h=numericalPoint p a' c' h') : a=a' ∧ c=c' := by
  have he : pointPrime p a c h = pointPrime p a' c' h' := congrArg PrimeSpectrum.asIdeal H
  have hs : pointS p-pointConst p a ∈ pointPrime p a c h := by
    change pointEval p a c h (pointS p-pointConst p a)=0
    rw [map_sub,eval_s,eval_const,sub_self]
  have hz : pointZ p-pointConst p c ∈ pointPrime p a c h := by
    change pointEval p a c h (pointZ p-pointConst p c)=0
    rw [map_sub,eval_z,eval_const,sub_self]
  rw [he] at hs hz
  change pointEval p a' c' h' (pointS p-pointConst p a)=0 at hs
  change pointEval p a' c' h' (pointZ p-pointConst p c)=0 at hz
  rw [map_sub,eval_s,eval_const] at hs
  rw [map_sub,eval_z,eval_const] at hz
  exact ⟨(sub_eq_zero.mp hs).symm,(sub_eq_zero.mp hz).symm⟩
theorem actual_finite_coords {a c a' c' : K} {h : 4*c^3=a^6-1} {h' : 4*c'^3=a'^6-1}
    (H : fChart K (finitePoint a c h) = fChart K (finitePoint a' c' h')) : a=a' ∧ c=c' :=
  numericalPoint_coords ((fChart K).isOpenEmbedding.injective H)
theorem actual_infinity_coords {c c' : K} {h : 4*c^3=1} {h' : 4*c'^3=1}
    (H : iChart K (infinityPoint c h) = iChart K (infinityPoint c' h')) : c=c' :=
  (numericalPoint_coords ((iChart K).isOpenEmbedding.injective H)).2
#print axioms actual_finite_coords
#print axioms actual_infinity_coords
end RR1296D3ActualNumericalPointInjective
