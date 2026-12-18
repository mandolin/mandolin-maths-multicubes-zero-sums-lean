import Multicubes.RR1296Sample
import Mathlib
namespace Multicubes
def rrInverseCheck {n : ℕ} (A B : Matrix (Fin n) (Fin n) RRField) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => (A * B) i j == (1 : Matrix (Fin n) (Fin n) RRField) i j

theorem rrInverseCheck_sound {n : ℕ} {A B : Matrix (Fin n) (Fin n) RRField}
    (h : rrInverseCheck A B = true) : A * B = 1 := by
  ext i j
  unfold rrInverseCheck at h
  have hi := List.all_eq_true.mp h i (by simp)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (by simp))

theorem rrInverseCheck_det {n : ℕ} {A B : Matrix (Fin n) (Fin n) RRField}
    (h : rrInverseCheck A B = true) : A.det ≠ 0 := by
  have hd := congrArg Matrix.det (rrInverseCheck_sound h)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro hz
  rw [hz, zero_mul] at hd
  exact (show (0 : RRField) ≠ 1 by decide) hd

theorem rrInverseCheck_identity_test :
    rrInverseCheck (1 : Matrix (Fin 3) (Fin 3) RRField) 1 = true := by decide
def rrTestA : Matrix (Fin 2) (Fin 2) RRField := !![1,2;3,7]
def rrTestB : Matrix (Fin 2) (Fin 2) RRField := !![7,-2;-3,1]
theorem rrInverseCheck_nontrivial_test : rrInverseCheck rrTestA rrTestB = true := by decide
theorem rrTestA_det_ne_zero : rrTestA.det ≠ 0 :=
  rrInverseCheck_det rrInverseCheck_nontrivial_test
end Multicubes
