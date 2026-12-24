import RR1296D4B2ActualEmbed96
import Mathlib.LinearAlgebra.Matrix.Trace
namespace RR1296D4B2ActualOldTrace
open scoped BigOperators
variable {R : Type*} [CommRing R]
/-- Old cub() and mul() formulas, literally as in Tower137. -/
def cub (x y : Fin 3→R) : Fin 3→R := ![x 0*y 0+2*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+2*x 2*y 2,x 0*y 2+x 1*y 1+x 2*y 0]
def lo (x : Fin 6→R) : Fin 3→R := ![x 0,x 1,x 2]
def hi (x : Fin 6→R) : Fin 3→R := ![x 3,x 4,x 5]
def oldMul (x y : Fin 6→R) : Fin 6→R :=
  ![cub (lo x) (lo y) 0-cub (hi x) (hi y) 0,cub (lo x) (lo y) 1-cub (hi x) (hi y) 1,cub (lo x) (lo y) 2-cub (hi x) (hi y) 2,
  cub (lo x) (hi y) 0+cub (hi x) (lo y) 0,cub (lo x) (hi y) 1+cub (hi x) (lo y) 1,cub (lo x) (hi y) 2+cub (hi x) (lo y) 2]
def oneCol (j : Fin 6) : Fin 6→R := fun i=>if i=j then 1 else 0
theorem actual_old_diag (x : Fin 6→R) (j : Fin 6) : oldMul x (oneCol j) j=x 0 := by
  fin_cases j <;> simp [oldMul,cub,lo,hi,oneCol]
theorem actual_old_mul_zero (x : Fin 6→R) (j : Fin 6) : oldMul x (oneCol j) j=x 0 := actual_old_diag _ _
def baseCol (X : Fin 16→Fin 6→R) (ds : Nat→R) (j m : Fin 16) (l : Fin 6) : Fin 6→R :=
  ∑ i : Fin 16,if i.val^^^j.val=m.val then ds (i.val&&&j.val) • oldMul (X i) (oneCol l) else 0
theorem xor_diagonal_idx (i j : Fin 16) : i.val^^^j.val=j.val ↔ i=0 := by decide +revert
theorem and_zero_idx (j : Fin 16) : (0:Nat)&&&j.val=0 := by simp
theorem actual_mask_diag (X : Fin 16→Fin 6→R) (ds : Nat→R) (hds:ds 0=1) (j : Fin 16) (l : Fin 6) :
    baseCol X ds j j l l = X 0 0 := by
  unfold baseCol
  simp_rw [xor_diagonal_idx]
  have H : (∑ i : Fin 16,if i=0 then ds (i.val&&&j.val) • oldMul (X i) (oneCol l) else 0)=
      ds 0 • oldMul (X 0) (oneCol l) := by
    rw [Finset.sum_ite_eq'];simp
  rw [H,hds,one_smul,actual_old_diag]
def actualOldMat (X : Fin 16→Fin 6→R) (ds : Nat→R) : Matrix (Fin 16×Fin 6) (Fin 16×Fin 6) R :=
  fun i j=>baseCol X ds j.1 i.1 j.2 i.2
theorem actual_trace96 (X : Fin 16→Fin 6→R) (ds : Nat→R) (hds:ds 0=1) :
    Matrix.trace (actualOldMat X ds)=96*X 0 0 := by
  unfold Matrix.trace Matrix.diag actualOldMat
  simp_rw [actual_mask_diag X ds hds]
  norm_num
#print axioms actual_old_diag
#print axioms actual_mask_diag
#print axioms actual_trace96
end RR1296D4B2ActualOldTrace
