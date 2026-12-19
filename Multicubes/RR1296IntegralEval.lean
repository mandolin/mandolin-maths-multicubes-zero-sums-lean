import Multicubes.RR1296PivotExtract
namespace Multicubes
noncomputable def rrIntegralEval : MvPolynomial (Fin 2) ℤ →+* RRField :=
  MvPolynomial.eval₂Hom (Int.castRingHom RRField) ![42704,17682]

theorem rrIntegralEval_u :
    rrIntegralEval (MvPolynomial.X (0 : Fin 2) ^ 3 - 2) = 0 := by
  simp [rrIntegralEval, rr_sample_u]

theorem rrIntegralEval_i :
    rrIntegralEval (MvPolynomial.X (1 : Fin 2) ^ 2 + 1) = 0 := by
  simp [rrIntegralEval, rr_sample_i]

theorem rrIntegralPivot_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) ℤ))
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, rrIntegralEval (A i j) = M i j)
    (h : rrInverseCheck M B = true) : A.det ≠ 0 := by
  apply rrInverseCheck_specialization_eq rrIntegralEval A M B
  · ext i j
    exact he i j
  · exact h
end Multicubes
