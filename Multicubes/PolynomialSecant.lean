import Multicubes.Secant

namespace Multicubes

noncomputable def polyMixed {r n : ℕ} (F G : PolyMap r n) :
    MvPolynomial (Fin r) ℤ := ∑ i, F i ^ 2 * G i

noncomputable def polySecant {r n : ℕ} (F G : PolyMap r n) :
    PolyMap r n :=
  fun i => polyMixed G F * F i + (-polyMixed F G) * G i

private theorem combination_ring {R : Type*} [CommRing R] {n : ℕ}
    (F G : Fin n → R) (s t : R) :
    (∑ i, (s*F i+t*G i)^3) =
      s^3*(∑ i, (F i)^3) + 3*s^2*t*(∑ i, F i^2*G i) +
      3*s*t^2*(∑ i, G i^2*F i) + t^3*(∑ i, (G i)^3) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem cross_cancel_ring {R : Type*} [CommRing R] (a b : R) :
    b^3*0 + 3*b^2*(-a)*a + 3*b*(-a)^2*b + (-a)^3*0 = 0 := by
  ring

theorem polySecant_zero {r n : ℕ} (F G : PolyMap r n)
    (hF : IsZeroMap F) (hG : IsZeroMap G) :
    IsZeroMap (polySecant F G) := by
  unfold IsZeroMap at *
  unfold polySecant
  rw [combination_ring, hF, hG]
  exact cross_cancel_ring (polyMixed F G) (polyMixed G F)

theorem secant_reverse_scalar (a b x y : ℤ) :
    (a*b^2)*(b*x-a*y) - (-(a^2*b^2))*y = a*b^3*x := by
  ring

theorem secant_reverse {n : ℕ} (x y : Fin n → ℤ) :
    let a := mixed x y
    let b := mixed y x
    ∀ i, (a*b^2)*secant x y i + (a^2*b^2)*y i = a*b^3*x i := by
  dsimp [secant]
  intro i
  ring

end Multicubes
