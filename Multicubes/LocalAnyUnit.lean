import Multicubes.LocalUnitBridge
namespace Multicubes

def localOrdered (x : Fin 5 → ℤ) (j : Fin 5) : Fin 5 → ℤ :=
  permute (Equiv.swap 0 j) x

theorem localOrdered_first (x : Fin 5 → ℤ) (j : Fin 5) :
    localOrdered x j 0 = x j := by
  simp [localOrdered, permute]

theorem localOrdered_zero (x : Fin 5 → ℤ) (j : Fin 5)
    (h : cubeSum x = 0) :
    (localOrdered x j 0)^3+(localOrdered x j 1)^3+
    (localOrdered x j 2)^3+(localOrdered x j 3)^3+
    (localOrdered x j 4)^3 = 0 := by
  have hh := cubeSum_permute (Equiv.swap 0 j) x
  rw [h] at hh
  simpa [cubeSum, Fin.sum_univ_succ, localOrdered, add_assoc] using hh

def localScaledResidues (m : ℕ) (x : Fin 5 → ℤ) (j : Fin 5) : List ℕ :=
  let y := localOrdered x j
  [y 0*y 0,y 0*y 1,y 0*y 2,y 0*y 3,y 0*y 4].map (residueNat m)

theorem two_any_unit_witness (x : Fin 5 → ℤ) (h : cubeSum x = 0)
    (j : Fin 5) (hj : x j % 2 = 1) :
    ∃ w ∈ twoWitnessRows, checkWitnessRow 2 (localScaledResidues 8 x j) w = true := by
  have hu : localOrdered x j 0 % 2 = 1 := by rw [localOrdered_first]; exact hj
  exact two_first_unit_witness _ _ _ _ _ (localOrdered_zero x j h) hu

theorem three_any_unit_witness (x : Fin 5 → ℤ) (h : cubeSum x = 0)
    (j : Fin 5) (hj : x j % 3 ≠ 0) :
    ∃ w ∈ threeWitnessRows, checkWitnessRow 3 (localScaledResidues 3 x j) w = true := by
  have hu : localOrdered x j 0 % 3 ≠ 0 := by rw [localOrdered_first]; exact hj
  exact three_first_unit_witness _ _ _ _ _ (localOrdered_zero x j h) hu

end Multicubes
