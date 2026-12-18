import Multicubes.RR1296Convolution
import Mathlib
open Polynomial
namespace Multicubes
noncomputable def rrPoly : List RRField → Polynomial RRField
  | [] => 0
  | a :: as => C a + X * rrPoly as

theorem rrPoly_coeff (a : List RRField) (i : ℕ) :
    (rrPoly a).coeff i = rrCoeff a i := by
  induction a generalizing i with
  | nil => simp [rrPoly, rrCoeff]
  | cons x xs ih =>
    cases i with
    | zero => simp [rrPoly, rrCoeff]
    | succ i =>
      simp [rrPoly, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih, rrCoeff]

theorem rrPoly_injective_coeff (a b : List RRField)
    (h : ∀ i, rrCoeff a i = rrCoeff b i) : rrPoly a = rrPoly b := by
  ext i
  rw [rrPoly_coeff, rrPoly_coeff, h i]
end Multicubes
