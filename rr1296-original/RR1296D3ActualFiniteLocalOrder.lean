import RR1296D3ActualFinitePointPrincipal
import RR1296D3AffineSeriesBinding
import RR1296D3ActualRamifiedSection
namespace RR1296D3ActualFiniteLocalOrder
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualFiniteSection RR1296D3ActualRamifiedSection RR1296D3QuarticJets
open RR1296D3ActualFinitePointPrincipal RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing RR1296D3AffinePointLocalSeries RR1296D3AffineSeriesBinding RR1296D3LocalPointCofactor
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => actualCurvePoly (K:=K)
theorem finite_series_const (a c : K) (h : 4*c^3=a^6-1) (Z : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z=c) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1) :
    PowerSeries.constantCoeff.comp (actualAffineToFinite a Z hZ) = pointEval P a c (finite_point_valid a c h) := by
  apply point_constant_compat
  · intro k
    simp [pointConst,actualAffineToFinite,finiteBaseEval,AdjoinRoot.lift_of]
  · have hs : actualAffineToFinite a Z hZ (pointS P)=localS a := by
      simp [pointS,actualAffineToFinite,finiteBaseEval,AdjoinRoot.lift_of]
    rw [hs,localS_coeff_zero]
  · rwa [pointZ,finite_root_image]
theorem finite_series_order (a c : K) (h : 4*c^3=a^6-1) (hc : c≠0) (Z : PowerSeries K)
    (hz : PowerSeries.constantCoeff Z=c) (hZ : PowerSeries.C (4:K)*Z^3=localS a^6-1)
    (n : ℕ) (x : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToFinite a Z hZ x ↔
    pointLocalMap P a c (finite_point_valid a c h) x ∈ (IsLocalRing.maximalIdeal (PointLocal P a c (finite_point_valid a c h)))^n := by
  let φ := actualAffineToFinite a Z hZ
  have hφ := finite_series_const a c h Z hz hZ
  let t := pointLocalMap P a c (finite_point_valid a c h) (pointS P-pointConst P a)
  have ht : pointLocalSeries P a c (finite_point_valid a c h) φ hφ t = PowerSeries.X := by
    change pointLocalSeries P a c (finite_point_valid a c h) φ hφ (algebraMap _ _ _) = PowerSeries.X
    rw [local_series_map,map_sub]
    simp [φ,pointS,pointConst,actualAffineToFinite,finiteBaseEval,AdjoinRoot.lift_of,localS]
  have H := local_series_ideal_power P a c (finite_point_valid a c h) φ hφ t ht (finite_nonramified_principal a c h hc) n
    (pointLocalMap P a c (finite_point_valid a c h) x)
  change (PowerSeries.X : PowerSeries K)^n ∣ pointLocalSeries P a c (finite_point_valid a c h) φ hφ (algebraMap _ _ x) ↔ _ at H
  rwa [local_series_map] at H
theorem ramified_series_const (a : K) (h : 4*(0:K)^3=a^6-1) (S : PowerSeries K)
    (hs : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3) :
    PowerSeries.constantCoeff.comp (actualAffineToRamified S hS) = pointEval P a 0 (finite_point_valid a 0 h) := by
  apply point_constant_compat
  · intro k
    simp [pointConst,actualAffineToRamified,ramifiedBaseEval,AdjoinRoot.lift_of]
  · have h0 : actualAffineToRamified S hS (pointS P)=S := by
      simp [pointS,actualAffineToRamified,ramifiedBaseEval,AdjoinRoot.lift_of]
    rwa [h0]
  · rw [pointZ,ramified_root_image,PowerSeries.constantCoeff_X]
theorem ramified_series_order (a : K) (h : 4*(0:K)^3=a^6-1) (S : PowerSeries K)
    (hs : PowerSeries.constantCoeff S=a) (hS : S^6-1=PowerSeries.C (4:K)*(PowerSeries.X : PowerSeries K)^3)
    (n : ℕ) (x : ActualAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ actualAffineToRamified S hS x ↔
    pointLocalMap P a 0 (finite_point_valid a 0 h) x ∈ (IsLocalRing.maximalIdeal (PointLocal P a 0 (finite_point_valid a 0 h)))^n := by
  let φ := actualAffineToRamified S hS
  have hφ := ramified_series_const a h S hs hS
  let t := pointLocalMap P a 0 (finite_point_valid a 0 h) (pointZ P-pointConst P 0)
  have ht : pointLocalSeries P a 0 (finite_point_valid a 0 h) φ hφ t = PowerSeries.X := by
    change pointLocalSeries P a 0 (finite_point_valid a 0 h) φ hφ (algebraMap _ _ _) = PowerSeries.X
    rw [local_series_map,map_sub,map_zero,map_zero,sub_zero]
    exact ramified_root_image S hS
  have H := local_series_ideal_power P a 0 (finite_point_valid a 0 h) φ hφ t ht (finite_ramified_principal a h) n
    (pointLocalMap P a 0 (finite_point_valid a 0 h) x)
  change (PowerSeries.X : PowerSeries K)^n ∣ pointLocalSeries P a 0 (finite_point_valid a 0 h) φ hφ (algebraMap _ _ x) ↔ _ at H
  rwa [local_series_map] at H
#print axioms finite_series_order
#print axioms ramified_series_order
end RR1296D3ActualFiniteLocalOrder
