import Multicubes.LocalAnyUnit
namespace Multicubes

private theorem mixed_linear_aux {n : ℕ} (x y : Fin n → ℤ) (A B : ℤ) :
    mixed y (fun i => B*x i + (-A)*y i) =
      B*mixed y x - A*cubeSum y := by
  unfold mixed cubeSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mixed_quadratic_aux {n : ℕ} (x y : Fin n → ℤ) (A B : ℤ) :
    mixed (fun i => B*x i + (-A)*y i) y =
      B^2*mixed x y - (2*B*A)*mixed y x + A^2*cubeSum y := by
  unfold mixed cubeSum
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mixed_reverse_linear {n : ℕ} (x y : Fin n → ℤ)
    (hy : cubeSum y = 0) :
    mixed y (secant x y) = mixed y x ^ 2 := by
  unfold secant
  rw [mixed_linear_aux, hy]
  ring

theorem mixed_reverse_quadratic {n : ℕ} (x y : Fin n → ℤ)
    (hy : cubeSum y = 0) :
    mixed (secant x y) y = -mixed x y * mixed y x ^ 2 := by
  unfold secant
  rw [mixed_quadratic_aux, hy]
  ring

theorem secant_involution_scaled {n : ℕ} (x y : Fin n → ℤ)
    (hy : cubeSum y = 0) :
    secant (secant x y) y = fun i => mixed y x ^ 3 * x i := by
  funext i
  change mixed y (secant x y) * secant x y i +
    (-mixed (secant x y) y) * y i = _
  rw [mixed_reverse_linear x y hy, mixed_reverse_quadratic x y hy]
  unfold secant
  ring

end Multicubes
