import Multicubes.RR1296PolynomialMul
open Polynomial
namespace Multicubes
theorem rrQuotCheck_identity {r z q : List RRField}
    (h : rrQuotCheck r z q = true) :
    C (4 : RRField) * rrPoly z ^ 3 - X ^ 6 + 1 = rrPoly r * rrPoly q := by
  ext i
  have hc := rrQuotCheck_all_coeff h i
  simp only [← rrPoly_coeff, rrPoly_mul] at hc
  have hz : rrPoly z ^ 3 = rrPoly z * rrPoly z * rrPoly z := by ring
  rw [hz]
  simpa only [Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one] using hc

theorem rrQuotCheck_dvd {r z q : List RRField}
    (h : rrQuotCheck r z q = true) :
    rrPoly r ∣ C (4 : RRField) * rrPoly z ^ 3 - X ^ 6 + 1 :=
  ⟨rrPoly q, rrQuotCheck_identity h⟩

theorem rr_first_polynomial_dvd :
    rrPoly rrFirstR ∣ C (4 : RRField) * rrPoly rrFirstZ ^ 3 - X ^ 6 + 1 :=
  rrQuotCheck_dvd rr_first_quotient
end Multicubes
