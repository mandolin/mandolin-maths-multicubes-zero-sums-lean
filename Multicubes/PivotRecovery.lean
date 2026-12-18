import Multicubes.PivotBlock
namespace Multicubes
variable {R : Type*} [CommRing R]
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
theorem pivotBlock_scaled_recovery (A : Matrix n n R) (B : Matrix n k R)
    (x : n → R) (y : k → R) (h : A.mulVec x + B.mulVec y = 0) :
    pivotBlock A B y = (A.det • x, A.det • y) := by
  have hh : B.mulVec y = -(A.mulVec x) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [add_comm] using h
  simp only [pivotBlock, pivotVector_adjugate, hh, Matrix.mulVec_neg, neg_neg,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
end Multicubes
