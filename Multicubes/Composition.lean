import Multicubes.PolynomialSecant

namespace Multicubes

noncomputable def substitute {r s : ℕ}
    (G : Fin r → MvPolynomial (Fin s) ℤ) :
    MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin s) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C G

noncomputable def compose {r s n : ℕ}
    (F : PolyMap r n) (G : PolyMap s r) : PolyMap s n :=
  fun i => substitute G (F i)

theorem compose_zero {r s n : ℕ}
    (F : PolyMap r n) (G : PolyMap s r)
    (h : IsZeroMap F) : IsZeroMap (compose F G) := by
  unfold IsZeroMap at *
  have hh := congrArg (fun p => substitute G p) h
  simpa only [map_sum, map_pow, map_zero, compose] using hh

theorem scale_map_zero {r n : ℕ} (F : PolyMap r n)
    (q : MvPolynomial (Fin r) ℤ) (h : IsZeroMap F) :
    IsZeroMap (fun i => q * F i) := by
  unfold IsZeroMap at *
  simp only [mul_pow, ← Finset.mul_sum, h, mul_zero]

end Multicubes
