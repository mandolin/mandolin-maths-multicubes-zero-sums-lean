import Mathlib

namespace Multicubes

def cubeSum {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i, (x i)^3

theorem cube_pair (a b : ℤ) :
    a^3 + b^3 = (a+b)*(a^2-a*b+b^2) := by
  ring

theorem opposite_pair (a : ℤ) : a^3 + (-a)^3 = 0 := by
  ring

theorem cubeSum_zero (n : ℕ) : cubeSum (fun _ : Fin n => (0 : ℤ)) = 0 := by
  simp [cubeSum]

theorem cubeSum_scale {n : ℕ} (c : ℤ) (x : Fin n → ℤ) :
    cubeSum (fun i => c * x i) = c^3 * cubeSum x := by
  simp only [cubeSum, mul_pow, Finset.mul_sum]

end Multicubes
