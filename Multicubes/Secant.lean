import Multicubes.Scale

namespace Multicubes

def mixed {n : ℕ} (x y : Fin n → ℤ) : ℤ :=
  ∑ i, x i ^ 2 * y i

theorem cubeSum_combination {n : ℕ} (x y : Fin n → ℤ) (s t : ℤ) :
    cubeSum (fun i => s*x i+t*y i) =
      s^3*cubeSum x + 3*s^2*t*mixed x y +
      3*s*t^2*mixed y x + t^3*cubeSum y := by
  unfold cubeSum mixed
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

def secant {n : ℕ} (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun i => mixed y x * x i + (-mixed x y) * y i

theorem secant_zero {n : ℕ} (x y : Fin n → ℤ)
    (hx : cubeSum x = 0) (hy : cubeSum y = 0) :
    cubeSum (secant x y) = 0 := by
  unfold secant
  rw [cubeSum_combination, hx, hy]
  ring

end Multicubes
