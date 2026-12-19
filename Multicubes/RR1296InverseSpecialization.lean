import Multicubes.PivotSpecialization
import Multicubes.RR1296InverseCheck
namespace Multicubes
theorem rrInverseCheck_specialization {R : Type*} [CommRing R] {n : ℕ}
    (f : R →+* RRField) (A : Matrix (Fin n) (Fin n) R)
    (B : Matrix (Fin n) (Fin n) RRField)
    (h : rrInverseCheck (f.mapMatrix A) B = true) : A.det ≠ 0 :=
  pivot_det_nonzero_of_specialization f A (rrInverseCheck_det h)

theorem rrInverseCheck_specialization_eq {R : Type*} [CommRing R] {n : ℕ}
    (f : R →+* RRField) (A : Matrix (Fin n) (Fin n) R)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : f.mapMatrix A = M) (h : rrInverseCheck M B = true) :
    A.det ≠ 0 := by
  apply rrInverseCheck_specialization f A B
  rw [he]
  exact h
end Multicubes
