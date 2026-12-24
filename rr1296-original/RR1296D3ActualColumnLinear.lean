import RR1296D3AllLabelLocalSix
import RR1296D3ActualColumnSection
namespace RR1296D3ActualColumnLinear
open Multicubes Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualAffinePoleSpace
open RR1296D3ActualColumnSection RR1296D3Bridge RR1296D3AllLabelLocalSix
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def basisSection (b : RRLabel) (j : Fin (rrColumnCount (rrN b))) : ActualAffine K :=
  algebraMap (Polynomial K) (ActualAffine K) (Polynomial.X^(pickedMonomial b j).1) *
    (AdjoinRoot.root (actualCurvePoly (K:=K)))^(pickedMonomial b j).2
noncomputable def columnLinear (b : RRLabel) :
    (Fin (rrColumnCount (rrN b)) → K) →ₗ[K] ActualAffine K where
  toFun v := ∑ j, v j • basisSection b j
  map_add' v w := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
theorem columnLinear_eq (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) :
    columnLinear b v=(actualColumnPoleSpaceEquiv b v).val := by
  rw [actualColumnPoleSpace_monomial]
  change (∑ j, v j • basisSection b j)=_
  apply Finset.sum_congr rfl
  intro j _
  unfold basisSection
  rw [Algebra.smul_def,IsScalarTower.algebraMap_apply K (Polynomial K) (ActualAffine K),map_mul]
  rw [show algebraMap K (Polynomial K) (v j)=Polynomial.C (v j) from rfl]
  ring
theorem columnLinear_injective (b : RRLabel) :
    Function.Injective (columnLinear (K:=K) b) := by
  intro v w h
  rw [columnLinear_eq,columnLinear_eq] at h
  exact (actualColumnPoleSpaceEquiv b).injective (Subtype.ext h)
#print axioms columnLinear_eq
#print axioms columnLinear_injective
end RR1296D3ActualColumnLinear

