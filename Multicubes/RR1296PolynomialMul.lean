import Multicubes.RR1296Polynomial
open Polynomial
namespace Multicubes
theorem rrPoly_mul_coeff_range (a b : List RRField) (i : ℕ) :
    (rrPoly a * rrPoly b).coeff i =
      ∑ j ∈ Finset.range (i+1), rrCoeff a j * rrCoeff b (i-j) := by
  rw [Polynomial.coeff_mul]
  simp only [rrPoly_coeff]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => rrCoeff a j * rrCoeff b k) i

theorem rrPoly_mul_coeff_outside (a b : List RRField) (i : ℕ)
    (hi : a.length + b.length - 1 ≤ i) :
    (rrPoly a * rrPoly b).coeff i = 0 := by
  rw [rrPoly_mul_coeff_range]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases ha : a.length ≤ j
  · simp [rrCoeff_outside _ _ ha]
  · have hb : b.length ≤ i-j := by omega
    simp [rrCoeff_outside _ _ hb]

theorem rrPoly_mul (a b : List RRField) :
    rrPoly (rrMul a b) = rrPoly a * rrPoly b := by
  ext i
  rw [rrPoly_coeff]
  by_cases hi : i < a.length + b.length - 1
  · rw [rrMul_coeff_inside _ _ _ hi, rrPoly_mul_coeff_range]
    change ((List.range (i+1)).map (fun j => rrCoeff a j * rrCoeff b (i-j))).sum = _
    induction (i+1) with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  · have h := Nat.le_of_not_gt hi
    rw [rrMul_coeff_outside _ _ _ h, rrPoly_mul_coeff_outside _ _ _ h]
end Multicubes
