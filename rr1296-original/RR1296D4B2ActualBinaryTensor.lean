import RR1296D4B2ActualGammaIdempotentWitness
import Mathlib.LinearAlgebra.Matrix.Trace
namespace RR1296D4B2ActualBinaryTensor
open scoped BigOperators
variable {R : Type*} [CommRing R]
/-- The three columns of the original Binary6 multiplication table at c=1,d=0,
    in the actual ordered basis (1,w,h). -/
def mulTable (a b : R) (i j : Fin 3) : Fin 3 → R :=
  ![![![1,0,0],![0,1,0],![0,0,1]],
    ![![0,1,0],![0,-b,a],![0,-1,0]],
    ![![0,0,1],![0,-1,0],![0,0,-1]]] i j
def vCoeff : Fin 3 → R := ![1,0,1]
def mulV (a b : R) (i : Fin 3) (k : Fin 3) : R :=
  ∑ j : Fin 3,vCoeff j * mulTable a b j i k
theorem actual_mulV_col (a b : R) (i k : Fin 3) :
    mulV a b i k = if i=0 then vCoeff k else 0 := by
  fin_cases i <;> fin_cases k <;> simp [mulV,mulTable,vCoeff,Fin.sum_univ_succ]
/-- The projection row is the constant coefficient. Its section is 1+h. -/
theorem actual_v_project (a b : R) (x : Fin 3→R) (k : Fin 3) :
    ∑ i : Fin 3,mulV a b i k*x i = vCoeff k*x 0 := by
  simp_rw [actual_mulV_col]
  simp [Fin.sum_univ_succ]
def fourV (k : Fin 4→Fin 3) : R := ∏ j,vCoeff (k j)
def fourMulV (a b : Fin 4→R) (i k : Fin 4→Fin 3) : R :=
  ∏ j,mulV (a j) (b j) (i j) (k j)
theorem actual_fourV_col (a b : Fin 4→R) (i k : Fin 4→Fin 3) :
    fourMulV a b i k = if i=0 then fourV k else 0 := by
  by_cases eq : i=0
  · subst i; simp [fourMulV,fourV,actual_mulV_col]
  · have hex : ∃ j : Fin 4,i j≠0 := by
      by_contra! h; exact eq (funext h)
    obtain ⟨j,hj⟩ := hex
    rw [if_neg eq,fourMulV]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [actual_mulV_col,hj]
theorem actual_fourV_project (a b : Fin 4→R) (x : (Fin 4→Fin 3)→R) (k : Fin 4→Fin 3) :
    ∑ i : Fin 4→Fin 3,fourMulV a b i k*x i = fourV k*x 0 := by
  classical
  simp_rw [actual_fourV_col]
  simp only [ite_mul,zero_mul]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (by simp)
#print axioms actual_mulV_col
#print axioms actual_fourV_project
end RR1296D4B2ActualBinaryTensor
