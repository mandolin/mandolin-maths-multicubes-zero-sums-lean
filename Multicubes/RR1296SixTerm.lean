import Multicubes.RR1296ClearedPivot
namespace Multicubes
noncomputable def rrU : RRIntegralRing :=
  Ideal.Quotient.mk rrRelations (MvPolynomial.X (0 : Fin 2))
noncomputable def rrI : RRIntegralRing :=
  Ideal.Quotient.mk rrRelations (MvPolynomial.X (1 : Fin 2))

theorem rrU_cube : rrU ^ 3 = 2 := by
  have h := rrQuotient_u_relation
  simpa [rrU, sub_eq_zero] using h

theorem rrI_square : rrI ^ 2 = -1 := by
  have h := rrQuotient_i_relation
  have h' : rrI ^ 2 + 1 = 0 := by simpa [rrI] using h
  linear_combination h'

noncomputable def rrSixTerm (a : Fin 3 → Fin 2 → ℤ) : RRIntegralRing :=
  ∑ j : Fin 3, ∑ k : Fin 2, (a j k : RRIntegralRing) * rrU ^ j.val * rrI ^ k.val

theorem rrSixTerm_eval (a : Fin 3 → Fin 2 → ℤ) :
    rrQuotientEval (rrSixTerm a) =
      ∑ j : Fin 3, ∑ k : Fin 2, (a j k : RRField) *
        (42704 : RRField) ^ j.val * (17682 : RRField) ^ k.val := by
  simp [rrSixTerm, rrU, rrI, rrQuotientEval_mk, rrIntegralEval]
end Multicubes
