import Multicubes.RR1296InverseSpecialization
namespace Multicubes
def rrPivotExtract {R : Type*} {m k n : ℕ}
    (J : Matrix (Fin m) (Fin k) R) (rows : Fin n → Fin m)
    (cols : Fin n → Fin k) : Matrix (Fin n) (Fin n) R :=
  fun i j => J (rows i) (cols j)

theorem rrPivotExtract_map {R : Type*} [CommRing R] {m k n : ℕ}
    (f : R →+* RRField) (J : Matrix (Fin m) (Fin k) R)
    (rows : Fin n → Fin m) (cols : Fin n → Fin k) :
    f.mapMatrix (rrPivotExtract J rows cols) =
      rrPivotExtract (J.map f) rows cols := by
  ext i j
  rfl

theorem rrPivotExtract_det {R : Type*} [CommRing R] {m k n : ℕ}
    (f : R →+* RRField) (J : Matrix (Fin m) (Fin k) R)
    (rows : Fin n → Fin m) (cols : Fin n → Fin k)
    (M B : Matrix (Fin n) (Fin n) RRField)
    (he : ∀ i j, f (J (rows i) (cols j)) = M i j)
    (h : rrInverseCheck M B = true) :
    (rrPivotExtract J rows cols).det ≠ 0 := by
  apply rrInverseCheck_specialization_eq f (rrPivotExtract J rows cols) M B
  · ext i j
    exact he i j
  · exact h
end Multicubes
