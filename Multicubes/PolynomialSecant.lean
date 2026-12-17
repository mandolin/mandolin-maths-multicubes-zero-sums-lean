import Multicubes.Secant

namespace Multicubes

noncomputable def polyMixed {r n : ℕ} (F G : PolyMap r n) :
    MvPolynomial (Fin r) ℤ := ∑ i, F i ^ 2 * G i

noncomputable def polySecant {r n : ℕ} (F G : PolyMap r n) :
    PolyMap r n :=
  fun i => polyMixed G F * F i + (-polyMixed F G) * G i

theorem polySecant_zero {r n : ℕ} (F G : PolyMap r n)
    (hF : IsZeroMap F) (hG : IsZeroMap G) :
    IsZeroMap (polySecant F G) := by
  unfold IsZeroMap at *
  unfold polySecant
  have h :
      (∑ i, (polyMixed G F * F i + (-polyMixed F G) * G i)^3) =
        (polyMixed G F)^3 * (∑ i, (F i)^3) +
        3*(polyMixed G F)^2*(-polyMixed F G)*polyMixed F G +
        3*polyMixed G F*(-polyMixed F G)^2*polyMixed G F +
        (-polyMixed F G)^3*(∑ i, (G i)^3) := by
    unfold polyMixed
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, hF, hG]
  ring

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
