import RR1296D3ActualStalkVanishing
namespace RR1296D3ActualStalkFixedSingle
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3ActualStalkVanishing RR1296D3ActualSchemePointOrder RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K]
theorem single_finite_stalk_iff (a c : K) (h : 4*c^3=a^6-1) (hc : c≠0) (Z : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z=c) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1)
    (n : ℕ) (p : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToFinite a Z hZ p ↔ finiteStalkVanish a c n p := by
  rw [finiteStalkVanish_iff a c h n p]
  exact actual_finite_germ_order a c h hc Z hz hZ n p
theorem single_ramified_stalk_iff (a : K) (ha : a^6=1) (S : PowerSeries K)
    (hs : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (n : ℕ) (p : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToRamified S hS p ↔ finiteStalkVanish a 0 n p := by
  have h : 4*(0:K)^3=a^6-1 := by simp [ha]
  rw [finiteStalkVanish_iff a 0 h n p]
  exact actual_ramified_germ_order a h S hs hS n p
theorem single_infinity_stalk_iff (c : K) (h : 4*c^3=1) (W : PowerSeries K)
    (hw : PowerSeries.constantCoeff W=c) (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6)
    (n : ℕ) (p : InfinityAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ infinityAffineToSeries W hW p ↔ infinityStalkVanish c n p := by
  rw [infinityStalkVanish_iff c h n p]
  exact actual_infinity_germ_order c h W hw hW n p
theorem quadratic_sixth (a : K) (h : a^2+a+1=0) : a^6=1 := by
  have H : a^3=1 := by linear_combination (a-1)*h
  rw [show (6:ℕ)=3*2 by decide,pow_mul,H,one_pow]
#print axioms single_finite_stalk_iff
#print axioms single_ramified_stalk_iff
#print axioms single_infinity_stalk_iff
end RR1296D3ActualStalkFixedSingle
