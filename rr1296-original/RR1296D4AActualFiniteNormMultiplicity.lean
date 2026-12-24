import RR1296D4ABaseMultiplicity
namespace RR1296D4AActualFiniteNormMultiplicity
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D3ActualFiniteSection RR1296D4ANormLocalOrders RR1296D4ABaseMultiplicity RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem actual_finite_norm_multiplicity (p : ActualAffine K) (a w : K) (Z : PowerSeries K)
    (hp : sectionNorm p≠0) (hw : w^2+w+1=0) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    ((sectionNorm p).rootMultiplicity a : ℕ∞)=(finiteSeriesValue p a Z).order+
      (finiteSeriesValue p a (PowerSeries.C w*Z)).order+
      (finiteSeriesValue p a ((PowerSeries.C w)^2*Z)).order := by
  rw [←finiteBase_rootMultiplicity _ hp,finiteNormLocalOrder p a w Z hw hZ]
theorem conjugateZ_valid (a w : K) (Z : PowerSeries K) (hw : w^3=1)
    (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    PowerSeries.C (4:K)*(PowerSeries.C w*Z)^3=localS a^6-1 := by
  rw [mul_pow,←map_pow,hw,map_one,one_mul,hZ]
theorem actual_finite_norm_multiplicity_maps (p : ActualAffine K) (a w : K) (Z : PowerSeries K)
    (hp : sectionNorm p≠0) (hw : w^2+w+1=0) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    let h3 : w^3=1 := by linear_combination (w-1)*hw
    let h6 : (w^2)^3=1 := by rw [show (w^2)^3=(w^3)^2 by ring,h3,one_pow]
    ((sectionNorm p).rootMultiplicity a : ℕ∞)=(actualAffineToFinite a Z hZ p).order+
      (actualAffineToFinite a (PowerSeries.C w*Z) (conjugateZ_valid a w Z h3 hZ) p).order+
      (actualAffineToFinite a (PowerSeries.C (w^2)*Z) (conjugateZ_valid a (w^2) Z h6 hZ) p).order := by
  dsimp only
  rw [finiteSeriesValue_actual,finiteSeriesValue_actual,finiteSeriesValue_actual,map_pow]
  exact actual_finite_norm_multiplicity p a w Z hp hw hZ
#print axioms actual_finite_norm_multiplicity
#print axioms actual_finite_norm_multiplicity_maps
end RR1296D4AActualFiniteNormMultiplicity
