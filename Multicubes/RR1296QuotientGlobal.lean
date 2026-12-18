import Multicubes.RR1296QuotientBridge
namespace Multicubes
theorem rrCoeff_outside (a : List RRField) (i : ℕ) (h : a.length ≤ i) :
    rrCoeff a i = 0 := by
  unfold rrCoeff
  rw [List.getElem?_eq_none_iff.mpr h]
  rfl

theorem rrQuotCheck_all_coeff {r z q : List RRField}
    (h : rrQuotCheck r z q = true) (i : ℕ) :
    4*rrCoeff (rrMul (rrMul z z) z) i - (if i=6 then 1 else 0) +
      (if i=0 then 1 else 0) = rrCoeff (rrMul r q) i := by
  by_cases hi : i < max 7 (max (rrMul (rrMul z z) z).length (rrMul r q).length)
  · exact rrQuotCheck_coeff h i hi
  · have hb := Nat.le_of_not_gt hi
    have h7 : 7 ≤ i := le_trans (le_max_left _ _) hb
    have ha : (rrMul (rrMul z z) z).length ≤ i :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb)
    have hc : (rrMul r q).length ≤ i :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb)
    have h6 : i ≠ 6 := by omega
    have h0 : i ≠ 0 := by omega
    simp [rrCoeff_outside _ _ ha, rrCoeff_outside _ _ hc, h6, h0]
end Multicubes
