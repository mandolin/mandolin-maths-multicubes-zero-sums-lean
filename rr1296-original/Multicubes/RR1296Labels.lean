import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
namespace Multicubes
abbrev RRLabel := (Fin 4 → Fin 2) × (Fin 4 → Fin 3)
def rrWeight (b : RRLabel) : ℕ :=
  ∑ j : Fin 4, (![3,3,6,6] : Fin 4 → ℕ) j * (b.1 j).val
  + ∑ j : Fin 4, (![1,2,4,4] : Fin 4 → ℕ) j * (b.2 j).val
def rrN (b : RRLabel) : ℕ := 6 + (11 + rrWeight b) / 3
theorem rr_label_count : Fintype.card RRLabel = 1296 := by
  simp [RRLabel, Fintype.card_prod, Fintype.card_fun]
end Multicubes
