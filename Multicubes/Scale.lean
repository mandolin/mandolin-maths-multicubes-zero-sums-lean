import Multicubes.Cover

namespace Multicubes

theorem cubeSum_scale_zero {n : ℕ} (c : ℤ) (x : Fin n → ℤ)
    (h : cubeSum x = 0) : cubeSum (fun i => c * x i) = 0 := by
  rw [cubeSum_scale, h, mul_zero]

theorem scale_cancel {n : ℕ} (c : ℤ) (hc : c ≠ 0)
    (x : Fin n → ℤ) (h : cubeSum (fun i => c * x i) = 0) :
    cubeSum x = 0 := by
  rw [cubeSum_scale] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hc)

theorem cubic_expansion (a b s t : ℤ) :
    (s*a+t*b)^3 =
      s^3*a^3 + 3*s^2*t*a^2*b + 3*s*t^2*a*b^2 + t^3*b^3 := by
  ring

theorem secant_cancel (A B : ℤ) :
    B^2 * (-A) * A + B * (-A)^2 * B = 0 := by
  ring

end Multicubes
