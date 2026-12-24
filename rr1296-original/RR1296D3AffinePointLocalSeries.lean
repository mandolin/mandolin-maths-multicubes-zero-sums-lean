import RR1296D3AffinePointLocalRing
import RR1296D3LocalPowerSeriesOrder
import Mathlib.RingTheory.PowerSeries.Inverse
namespace RR1296D3AffinePointLocalSeries
open Polynomial RR1296D3AffinePointIdeal RR1296D3AffinePointLocalRing RR1296D3LocalPowerSeriesOrder
universe u
variable {K : Type u} [Field K]
variable (p : Polynomial (Polynomial K)) (a c : K) (h : p.eval₂ (evalRingHom a) c = 0)
theorem local_eval_ker : RingHom.ker (pointLocalEval p a c h) = IsLocalRing.maximalIdeal (PointLocal p a c h) := by
  symm
  apply (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le (RingHom.ker_ne_top _)
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal (pointPrime p a c h)]
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change pointLocalEval p a c h (algebraMap (AdjoinRoot p) (PointLocal p a c h) x) = 0
  rw [local_eval_map]
  exact hx
variable (φ : AdjoinRoot p →+* PowerSeries K)
variable (hφ : PowerSeries.constantCoeff.comp φ = pointEval p a c h)
noncomputable def pointLocalSeries : PointLocal p a c h →+* PowerSeries K :=
  IsLocalization.lift (M := (pointPrime p a c h).primeCompl) (g := φ) (by
    intro x
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    change (PowerSeries.constantCoeff.comp φ) x.val ≠ 0
    rw [hφ]
    exact x.prop)
theorem local_series_map (x : AdjoinRoot p) :
    pointLocalSeries p a c h φ hφ (algebraMap (AdjoinRoot p) (PointLocal p a c h) x) = φ x :=
  IsLocalization.lift_eq _ _
theorem local_series_const : PowerSeries.constantCoeff.comp (pointLocalSeries p a c h φ hφ) = pointLocalEval p a c h := by
  apply IsLocalization.ringHom_ext (pointPrime p a c h).primeCompl
  apply RingHom.ext
  intro x
  change PowerSeries.constantCoeff (pointLocalSeries p a c h φ hφ (algebraMap (AdjoinRoot p) (PointLocal p a c h) x)) =
    pointLocalEval p a c h (algebraMap (AdjoinRoot p) (PointLocal p a c h) x)
  rw [local_series_map, local_eval_map]
  exact RingHom.congr_fun hφ x
theorem local_series_ideal_power (t : PointLocal p a c h)
    (ht : pointLocalSeries p a c h φ hφ t=PowerSeries.X)
    (hm : IsLocalRing.maximalIdeal (PointLocal p a c h)=Ideal.span {t})
    (n : ℕ) (x : PointLocal p a c h) : (PowerSeries.X : PowerSeries K)^n ∣ pointLocalSeries p a c h φ hφ x ↔
      x ∈ (IsLocalRing.maximalIdeal (PointLocal p a c h))^n := by
  have hk : RingHom.ker (PowerSeries.constantCoeff.comp (pointLocalSeries p a c h φ hφ)) = Ideal.span {t} := by
    rw [local_series_const, local_eval_ker,hm]
  have H := ideal_power_iff _ _ ht hk n x
  rw [local_series_const,local_eval_ker] at H
  exact H
#print axioms local_series_ideal_power
end RR1296D3AffinePointLocalSeries
