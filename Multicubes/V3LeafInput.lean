import Multicubes.AtlasLeafControl
namespace Multicubes
namespace RingAtlas
variable {R : Type*} [CommRing R]

-- Section vthree: neutral input plus controller times displacement.
def inputControl {k : ℕ} (u t : Fin k → R) (c : R) : Fin k → R :=
  fun i => u i + c*(t i-u i)

theorem inputControl_zero {k : ℕ} (u t : Fin k → R) :
    inputControl u t 0 = u := by
  funext i
  simp [inputControl]

theorem inputControl_one {k : ℕ} (u t : Fin k → R) :
    inputControl u t 1 = t := by
  funext i
  simp only [inputControl, one_mul]
  ring

theorem controlled_leaf_valid {k : ℕ} (L : (Fin k → R) → RingAtlas R)
    (h : ∀ t, (L t).defect = 0) (u t : Fin k → R) (c : R) :
    (L (inputControl u t c)).defect = 0 :=
  h _

theorem controlled_leaf_zero {k : ℕ} (L : (Fin k → R) → RingAtlas R)
    (u t : Fin k → R) (h : L u = unit) :
    L (inputControl u t 0) = unit := by
  rw [inputControl_zero, h]

theorem controlled_leaf_one {k : ℕ} (L : (Fin k → R) → RingAtlas R)
    (u t : Fin k → R) : L (inputControl u t 1) = L t := by
  rw [inputControl_one]

end RingAtlas
end Multicubes
