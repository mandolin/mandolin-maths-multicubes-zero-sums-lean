import RR1296D3OpenChartGermOrder
import RR1296D3ActualFiniteLocalOrder
import RR1296D3ActualInfinityLocalOrder
namespace RR1296D3ActualSchemePointOrder
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
open RR1296D3ActualFinitePointPrincipal RR1296D3ActualInfinityPointPrincipal RR1296D3ActualFiniteLocalOrder RR1296D3ActualInfinityLocalOrder RR1296D3OpenChartGermOrder
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable {K : Type u} [Field K] [CharZero K]
noncomputable abbrev actualFiniteGerm (a c : K) (h : 4*c^3=a^6-1) :=
  chartGerm (CommRingCat.of (ActualAffine K)) (fChart K) (finitePoint a c h)
noncomputable abbrev actualInfinityGerm (c : K) (h : 4*c^3=1) :=
  chartGerm (CommRingCat.of (InfinityAffine K)) (iChart K) (infinityPoint c h)
theorem actual_finite_germ_order (a c : K) (h : 4*c^3=a^6-1) (hc : c≠0) (Z : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z=c) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1)
    (n : ℕ) (x : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToFinite a Z hZ x ↔
      actualFiniteGerm a c h x ∈ (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (fChart K (finitePoint a c h))))^n :=
  (finite_series_order a c h hc Z hz hZ n x).trans (chartGerm_mem_maximal_power (CommRingCat.of (ActualAffine K)) (fChart K) (finitePoint a c h) n x).symm
theorem actual_ramified_germ_order (a : K) (h : 4*(0:K)^3=a^6-1) (S : PowerSeries K)
    (hs : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (n : ℕ) (x : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToRamified S hS x ↔
      actualFiniteGerm a 0 h x ∈ (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (fChart K (finitePoint a 0 h))))^n :=
  (ramified_series_order a h S hs hS n x).trans (chartGerm_mem_maximal_power (CommRingCat.of (ActualAffine K)) (fChart K) (finitePoint a 0 h) n x).symm
theorem actual_infinity_germ_order (c : K) (h : 4*c^3=1) (W : PowerSeries K)
    (hw : PowerSeries.constantCoeff W=c) (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6)
    (n : ℕ) (x : InfinityAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ infinityAffineToSeries W hW x ↔
      actualInfinityGerm c h x ∈ (IsLocalRing.maximalIdeal ((actualCurve K).presheaf.stalk (iChart K (infinityPoint c h))))^n :=
  (infinity_series_order c h W hw hW n x).trans (chartGerm_mem_maximal_power (CommRingCat.of (InfinityAffine K)) (iChart K) (infinityPoint c h) n x).symm
#print axioms actual_finite_germ_order
#print axioms actual_ramified_germ_order
#print axioms actual_infinity_germ_order
end RR1296D3ActualSchemePointOrder
