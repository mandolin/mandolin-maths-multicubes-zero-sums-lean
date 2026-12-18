import Multicubes.PivotKernel
namespace Multicubes
variable {R : Type*} [CommRing R]
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
def pivotBlock (A : Matrix n n R) (B : Matrix n k R) (v : k → R) :
    (n → R) × (k → R) :=
  (-pivotVector A (B.mulVec v), A.det • v)
theorem pivotBlock_kernel (A : Matrix n n R) (B : Matrix n k R) (v : k → R) :
    A.mulVec (pivotBlock A B v).1 + B.mulVec (pivotBlock A B v).2 = 0 := by
  simp only [pivotBlock, Matrix.mulVec_neg, Matrix.mulVec_smul, pivotVector_identity]
  exact neg_add_cancel _
end Multicubes
