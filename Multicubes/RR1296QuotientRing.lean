import Multicubes.RR1296IntegralEval
namespace Multicubes
noncomputable def rrRelations : Ideal (MvPolynomial (Fin 2) ℤ) :=
  Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 3 - 2,
    MvPolynomial.X (1 : Fin 2) ^ 2 + 1}

theorem rrRelations_le_ker : rrRelations ≤ RingHom.ker rrIntegralEval := by
  apply Ideal.span_le.mpr
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact rrIntegralEval_u
  · exact rrIntegralEval_i

abbrev RRIntegralRing := MvPolynomial (Fin 2) ℤ ⧸ rrRelations

noncomputable def rrQuotientEval : RRIntegralRing →+* RRField :=
  Ideal.Quotient.lift rrRelations rrIntegralEval (fun _ hx => rrRelations_le_ker hx)

theorem rrQuotientEval_mk (x : MvPolynomial (Fin 2) ℤ) :
    rrQuotientEval (Ideal.Quotient.mk rrRelations x) = rrIntegralEval x := by
  rfl

theorem rrQuotientPivot_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) RRIntegralRing)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, rrQuotientEval (A i j) = M i j)
    (h : rrInverseCheck M B = true) : A.det ≠ 0 := by
  apply rrInverseCheck_specialization_eq rrQuotientEval A M B
  · ext i j
    exact he i j
  · exact h
theorem rrQuotient_u_relation :
    Ideal.Quotient.mk rrRelations (MvPolynomial.X (0 : Fin 2) ^ 3 - 2) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  simp

theorem rrQuotient_i_relation :
    Ideal.Quotient.mk rrRelations (MvPolynomial.X (1 : Fin 2) ^ 2 + 1) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  simp
end Multicubes
