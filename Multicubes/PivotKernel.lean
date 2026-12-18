import Mathlib.LinearAlgebra.Matrix.Adjugate
namespace Multicubes
variable {R : Type*} [CommRing R]
variable {n : Type*} [Fintype n] [DecidableEq n]
def pivotVector (A : Matrix n n R) (b : n → R) : n → R := A.cramer b
theorem pivotVector_identity (A : Matrix n n R) (b : n → R) :
    A.mulVec (pivotVector A b) = A.det • b := by
  exact Matrix.mulVec_cramer A b
theorem pivotVector_adjugate (A : Matrix n n R) (b : n → R) :
    pivotVector A b = A.adjugate.mulVec b := by
  exact Matrix.cramer_eq_adjugate_mulVec A b
end Multicubes
