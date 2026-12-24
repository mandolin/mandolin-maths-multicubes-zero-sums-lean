import RR1296D3ActualSchemePointOrder
import RR1296D3ActualRamifiedExistence
namespace RR1296D3ActualStalkVanishing
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualSchemePointOrder
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
open RR1296D3ActualRamifiedExistence RR1296D3BranchUnique
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] [CharZero K]
def finiteStalkVanish (a c : K) (n : ℕ) (p : ActualAffine K) : Prop :=
  ∃ h : 4*c^3=a^6-1, actualFiniteGerm a c h p ∈
    (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (fChart K (finitePoint a c h))))^n
def infinityStalkVanish (c : K) (n : ℕ) (p : InfinityAffine K) : Prop :=
  ∃ h : 4*c^3=1, actualInfinityGerm c h p ∈
    (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (iChart K (infinityPoint c h))))^n
theorem finiteStalkVanish_iff (a c : K) (h : 4*c^3=a^6-1) (n : ℕ) (p : ActualAffine K) :
    finiteStalkVanish a c n p ↔ actualFiniteGerm a c h p ∈
      (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (fChart K (finitePoint a c h))))^n := by
  constructor
  · rintro ⟨hh,H⟩; exact H
  · exact fun H => ⟨h,H⟩
theorem infinityStalkVanish_iff (c : K) (h : 4*c^3=1) (n : ℕ) (p : InfinityAffine K) :
    infinityStalkVanish c n p ↔ actualInfinityGerm c h p ∈
      (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (iChart K (infinityPoint c h))))^n := by
  constructor
  · rintro ⟨hh,H⟩; exact H
  · exact fun H => ⟨h,H⟩
theorem all_nonramified_series_iff (a c : K) (h : 4*c^3=a^6-1) (hc : c≠0) (n : ℕ) (p : ActualAffine K) :
    (∀ Z : PowerSeries K, PowerSeries.constantCoeff Z=c →
      ∀ hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1,
        (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToFinite a Z hZ p) ↔ finiteStalkVanish a c n p := by
  rw [finiteStalkVanish_iff a c h n p]
  constructor
  · intro H
    obtain ⟨Z,hZ,_⟩ := actual_curve_series_exists_unique a c (by norm_num) (by norm_num) hc h
    exact (actual_finite_germ_order a c h hc Z hZ.1 hZ.2 n p).mp (H Z hZ.1 hZ.2)
  · intro H Z hz hZ
    exact (actual_finite_germ_order a c h hc Z hz hZ n p).mpr H
theorem all_ramified_series_iff (a : K) (ha : a^6=1) (n : ℕ) (p : ActualAffine K) :
    (∀ S : PowerSeries K, PowerSeries.constantCoeff S=a →
      ∀ hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3,
        (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToRamified S hS p) ↔ finiteStalkVanish a 0 n p := by
  have h : 4*(0:K)^3=a^6-1 := by simp [ha]
  rw [finiteStalkVanish_iff a 0 h n p]
  constructor
  · intro H
    obtain ⟨S,hs,hS⟩ := actual_ramified_branch_exists a ha
    exact (actual_ramified_germ_order a h S hs hS n p).mp (H S hs hS)
  · intro H S hs hS
    exact (actual_ramified_germ_order a h S hs hS n p).mpr H
#print axioms all_nonramified_series_iff
#print axioms all_ramified_series_iff
end RR1296D3ActualStalkVanishing
