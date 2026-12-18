import Multicubes.PivotRecovery
namespace Multicubes
variable {R S : Type*} [CommRing R] [CommRing S]
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem pivot_det_nonzero_of_specialization (f : R →+* S) (A : Matrix n n R)
    (h : (f.mapMatrix A).det ≠ 0) : A.det ≠ 0 := by
  intro hz
  apply h
  rw [← f.map_det, hz, map_zero]
end Multicubes
