import RR1296D4ARamifiedNormOrder
namespace RR1296D4ARamifiedNormMultiplicity
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D4AActualSectionNorm RR1296D3ActualRamifiedSection RR1296D4ABaseMultiplicity RR1296D4ARamifiedNormOrder
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem actual_ramified_norm_multiplicity (p : ActualAffine K) (a w : K) (S : PowerSeries K)
    (hp : sectionNorm p≠0) (ha : a^6=1) (h0 : PowerSeries.constantCoeff S=a) (hw : w^2+w+1=0)
    (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    ((sectionNorm p).rootMultiplicity a : ℕ∞)=(actualAffineToRamified S hS p).order := by
  have H := ramifiedBase_rootMultiplicity _ hp a ha S h0 hS
  rw [ramifiedNormOrder p a w S ha h0 hw hS] at H
  generalize ho : (actualAffineToRamified S hS p).order = o at *
  have hfin : o≠⊤ := by
    intro ht
    rw [ht] at H
    simp [nsmul_eq_mul] at H
    have H' : (⊤:ℕ∞)=↑((sectionNorm p).rootMultiplicity a*3) := by exact_mod_cast H
    exact ENat.coe_ne_top _ H'.symm
  lift o to ℕ using hfin
  simp only [nsmul_eq_mul] at H
  exact_mod_cast (show (sectionNorm p).rootMultiplicity a=o by
    have HH : 3*o=(sectionNorm p).rootMultiplicity a*3 := by exact_mod_cast H
    omega)
#print axioms actual_ramified_norm_multiplicity
end RR1296D4ARamifiedNormMultiplicity

