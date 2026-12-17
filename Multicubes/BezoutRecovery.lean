import Multicubes.AtlasTree
namespace Multicubes

theorem linear_recovery {k n : ℕ} (d c : Fin k → ℤ)
    (x : Fin n → ℤ) (y : Fin k → Fin n → ℤ)
    (hy : ∀ j i, y j i = d j * x i)
    (hc : ∑ j, c j * d j = 1) :
    (fun i => ∑ j, c j * y j i) = x := by
  funext i
  simp only [hy, ← mul_assoc, ← Finset.sum_mul, hc, one_mul]

theorem absorb_scale {k n : ℕ} (s : ℤ) (c : Fin k → ℤ)
    (y : Fin k → Fin n → ℤ) :
    (fun i => s * (∑ j, c j * y j i)) =
      (fun i => ∑ j, (s*c j)*y j i) := by
  funext i
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Multicubes
