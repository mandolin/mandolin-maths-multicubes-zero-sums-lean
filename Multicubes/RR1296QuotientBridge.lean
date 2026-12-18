import Multicubes.RR1296QuotientAll
namespace Multicubes
theorem rrQuotCheck_coeff {r z q : List RRField}
    (h : rrQuotCheck r z q = true) (i : ℕ)
    (hi : i < max 7 (max (rrMul (rrMul z z) z).length (rrMul r q).length)) :
    4*rrCoeff (rrMul (rrMul z z) z) i - (if i=6 then 1 else 0) +
      (if i=0 then 1 else 0) = rrCoeff (rrMul r q) i := by
  unfold rrQuotCheck at h
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp hh
end Multicubes
