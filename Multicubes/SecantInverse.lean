import Multicubes.LocalAnyUnit
namespace Multicubes

theorem mixed_reverse_linear {n : ℕ} (x y : Fin n → ℤ)
    (hy : cubeSum y = 0) :
    mixed y (secant x y) = mixed y x ^ 2 := by
  calc
    _ = mixed y x * mixed y x - mixed x y * cubeSum y := by
      unfold mixed cubeSum secant
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hy]; ring

theorem mixed_reverse_quadratic {n : ℕ} (x y : Fin n → ℤ)
    (hy : cubeSum y = 0) :
    mixed (secant x y) y = -mixed x y * mixed y x ^ 2 := by
  calc
    _ = mixed y x ^ 2 * mixed x y -
        2 * mixed y x * mixed x y * mixed y x +
        mixed x y ^ 2 * cubeSum y := by
      unfold mixed cubeSum secant
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hy]; ring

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
