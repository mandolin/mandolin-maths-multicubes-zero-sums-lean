import RR1296D3InfinityActualBranch
import Mathlib.RingTheory.LaurentSeries
namespace RR1296D3InfinityLaurent
open RR1296D3InfinityFormalSection RR1296D3InfinityActualBranch
open HahnSeries
open scoped BigOperators LaurentSeries
variable {K : Type*} [Field K]
noncomputable def rawAt (m : Nat) (p : Fin 3 → Polynomial K)
    (W : PowerSeries K) : LaurentSeries K :=
  ∑ j : Fin 3, ∑ a : Fin (m-2*j.val+1),
    single (-(a.val : Int)-2*j.val) ((p j).coeff a.val) * (W : LaurentSeries K)^j.val
theorem normalization (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K) (W : PowerSeries K) :
    single (m : Int) (1 : K) * rawAt m p W = (normalizedAt m p W : LaurentSeries K) := by
  classical
  unfold rawAt normalizedAt
  rw [Finset.mul_sum]
  change _ = (ofPowerSeries ℤ K) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_assoc,single_mul_single]
  simp only [one_mul,map_mul,map_pow]
  rw [ofPowerSeries_C,ofPowerSeries_X,← RatFunc.single_one_eq_pow]
  change _ = single 0 ((p j).coeff a.val) * single _ (1 : K) * _
  rw [single_mul_single,zero_add,mul_one]
  have h : (m : Int) + (-(a.val : Int)-2*j.val) = ((m-2*j.val-a.val : Nat) : Int) := by
    have ha := a.isLt
    have hj := j.isLt
    omega
  rw [h]
theorem normalization_coeff (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K)
    (W : PowerSeries K) :
    (rawAt m p W).coeff (-(m : Int)) = PowerSeries.constantCoeff (normalizedAt m p W) := by
  have H := congrArg (fun x : LaurentSeries K => x.coeff 0) (normalization m hm p W)
  simpa [HahnSeries.coeff_single_mul,PowerSeries.coeff_coe] using H
theorem no_lower_coeff (m : Nat) (hm : 4 ≤ m) (p : Fin 3 → Polynomial K)
    (W : PowerSeries K) (k : ℤ) (hk : k < -(m : Int)) :
    (rawAt m p W).coeff k=0 := by
  have H := congrArg (fun x : LaurentSeries K => x.coeff (k+(m : Int))) (normalization m hm p W)
  have H' : k+(m : Int) < 0 := by omega
  simp only [HahnSeries.coeff_single_mul,one_mul,PowerSeries.coeff_coe,if_pos H'] at H
  convert H using 2 <;> omega
#print axioms normalization
#print axioms normalization_coeff
#print axioms no_lower_coeff
end RR1296D3InfinityLaurent

