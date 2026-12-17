import Multicubes.AtlasGate
import Multicubes.BezoutRecovery
namespace Multicubes

theorem common_direction_combination {k n : ℕ}
    (d c : Fin k → ℤ) (x : Fin n → ℤ)
    (y : Fin k → Fin n → ℤ)
    (hy : ∀ j i, y j i = d j*x i) :
    (fun i => ∑ j, c j*y j i) =
      (fun i => (∑ j, c j*d j)*x i) := by
  funext i
  simp only [hy, ← mul_assoc, Finset.sum_mul]

theorem common_direction_zero {k n : ℕ}
    (d c : Fin k → ℤ) (x : Fin n → ℤ)
    (y : Fin k → Fin n → ℤ)
    (hx : cubeSum x = 0) (hy : ∀ j i, y j i = d j*x i) :
    cubeSum (fun i => ∑ j, c j*y j i) = 0 := by
  rw [common_direction_combination d c x y hy]
  exact cubeSum_scale_zero _ x hx

end Multicubes
