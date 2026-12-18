import Multicubes.RR1296QuotientGlobal
namespace Multicubes
theorem rrMul_length (a b : List RRField) :
    (rrMul a b).length = a.length + b.length - 1 := by
  simp [rrMul]

theorem rrMul_coeff_inside (a b : List RRField) (i : ℕ)
    (hi : i < a.length + b.length - 1) :
    rrCoeff (rrMul a b) i =
      ((List.range (i+1)).map fun j => rrCoeff a j * rrCoeff b (i-j)).sum := by
  simp [rrCoeff, rrMul, hi]

theorem rrMul_coeff_outside (a b : List RRField) (i : ℕ)
    (hi : a.length + b.length - 1 ≤ i) :
    rrCoeff (rrMul a b) i = 0 := by
  apply rrCoeff_outside
  simpa [rrMul_length] using hi
end Multicubes
