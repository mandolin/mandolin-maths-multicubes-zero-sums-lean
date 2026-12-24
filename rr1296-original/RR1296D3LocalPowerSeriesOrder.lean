import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Operations
namespace RR1296D3LocalPowerSeriesOrder
open Polynomial
universe u v
variable {K : Type u} [Field K] {R : Type v} [CommRing R]
variable (φ : R →+* PowerSeries K) (t : R)
theorem power_dvd_iff (ht : φ t=PowerSeries.X)
    (hker : RingHom.ker (PowerSeries.constantCoeff.comp φ) = Ideal.span {t})
    (n : ℕ) (x : R) : (PowerSeries.X : PowerSeries K)^n ∣ φ x ↔ t^n ∣ x := by
  constructor
  · induction n generalizing x with
    | zero => simp
    | succ n ih =>
      intro h
      have hX : (PowerSeries.X : PowerSeries K) ∣ φ x := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero _)) h
      have hx : x ∈ RingHom.ker (PowerSeries.constantCoeff.comp φ) := PowerSeries.X_dvd_iff.mp hX
      rw [hker,Ideal.mem_span_singleton] at hx
      obtain ⟨y,rfl⟩ := hx
      rw [map_mul,ht,pow_succ'] at h
      have h' : (PowerSeries.X : PowerSeries K)^n ∣ φ y := (mul_dvd_mul_iff_left PowerSeries.X_ne_zero).mp h
      obtain ⟨z,hz⟩ := ih y h'
      rw [hz,pow_succ',←mul_assoc]
      exact dvd_mul_right _ _
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_pow,ht]
    exact dvd_mul_right _ _
theorem ideal_power_iff (ht : φ t=PowerSeries.X)
    (hker : RingHom.ker (PowerSeries.constantCoeff.comp φ) = Ideal.span {t})
    (n : ℕ) (x : R) : (PowerSeries.X : PowerSeries K)^n ∣ φ x ↔
      x ∈ (RingHom.ker (PowerSeries.constantCoeff.comp φ))^n := by
  rw [hker,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact power_dvd_iff φ t ht hker n x
#print axioms ideal_power_iff
end RR1296D3LocalPowerSeriesOrder

