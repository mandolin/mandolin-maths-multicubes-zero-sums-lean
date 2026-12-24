import RR1296D3ActualInfinityPointPrincipal
import RR1296D3AffineSeriesBinding
namespace RR1296D3ActualInfinityLocalOrder
open Polynomial RR1296D3ActualInfinityAffine RR1296D3ActualInfinityPointPrincipal
open RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing RR1296D3AffinePointLocalSeries RR1296D3AffineSeriesBinding RR1296D3LocalPointCofactor
variable {K : Type*} [Field K] [CharZero K]
local notation "P" => infinityCurvePoly (K:=K)
theorem infinity_series_const (c : K) (h : 4*c^3=1) (W : PowerSeries K)
    (hw : PowerSeries.constantCoeff W=c) (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6) :
    PowerSeries.constantCoeff.comp (infinityAffineToSeries W hW) = pointEval P 0 c (infinity_point_valid c h) := by
  apply point_constant_compat
  · intro k
    simp [pointConst,infinityAffineToSeries,infinityBaseEval,AdjoinRoot.lift_of]
  · have hs : infinityAffineToSeries W hW (pointS P)=PowerSeries.X := by
      simp [pointS,infinityAffineToSeries,infinityBaseEval,AdjoinRoot.lift_of]
    rw [hs,PowerSeries.constantCoeff_X]
  · rwa [pointZ,infinity_root_image]
theorem infinity_series_order (c : K) (h : 4*c^3=1) (W : PowerSeries K)
    (hw : PowerSeries.constantCoeff W=c) (hW : PowerSeries.C (4:K)*W^3=1-PowerSeries.X^6)
    (n : ℕ) (x : InfinityAffine K) : (PowerSeries.X : PowerSeries K)^n ∣ infinityAffineToSeries W hW x ↔
    pointLocalMap P 0 c (infinity_point_valid c h) x ∈ (IsLocalRing.maximalIdeal (PointLocal P 0 c (infinity_point_valid c h)))^n := by
  let φ := infinityAffineToSeries W hW
  have hφ := infinity_series_const c h W hw hW
  let t := pointLocalMap P 0 c (infinity_point_valid c h) (pointS P-pointConst P 0)
  have ht : pointLocalSeries P 0 c (infinity_point_valid c h) φ hφ t = PowerSeries.X := by
    change pointLocalSeries P 0 c (infinity_point_valid c h) φ hφ (algebraMap _ _ _) = PowerSeries.X
    rw [local_series_map,map_sub,map_zero,map_zero,sub_zero]
    simp [φ,pointS,infinityAffineToSeries,infinityBaseEval,AdjoinRoot.lift_of]
  have H := local_series_ideal_power P 0 c (infinity_point_valid c h) φ hφ t ht (infinity_point_principal c h) n
    (pointLocalMap P 0 c (infinity_point_valid c h) x)
  change (PowerSeries.X : PowerSeries K)^n ∣ pointLocalSeries P 0 c (infinity_point_valid c h) φ hφ (algebraMap _ _ x) ↔ _ at H
  rwa [local_series_map] at H
#print axioms infinity_series_order
end RR1296D3ActualInfinityLocalOrder
