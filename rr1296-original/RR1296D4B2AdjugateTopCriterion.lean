import RR1296D4B2ActualRowRecovery
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RR1296D4B2AdjugateTopCriterion
open Matrix
open scoped BigOperators
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def zeroSlot (x : ι→K) (j : ι) : ι→K := fun k=>if k=j then 0 else x k
theorem updateCol_mulVec_split (A : Matrix ι ι K) (b x : ι→K) (j : ι) :
    (A.updateCol j b)*ᵥx = A*ᵥ(zeroSlot x j)+x j • b := by
  funext i
  change (∑ k, (A.updateCol j b) i k*x k)=(∑ k,A i k*zeroSlot x j k)+x j*b i
  have H : (∑ k : ι, if k=j then x j*b i else 0)=x j*b i := by simp
  rw [←H,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=j
  · subst k; simp [zeroSlot,Matrix.updateCol_apply,mul_comm]
  · simp [zeroSlot,Matrix.updateCol_apply,hk]
theorem top_adjugate_nonzero_of_eval_kernel (A : Matrix ι ι K) (b : ι→K) (j : ι)
    (φ : (ι→K)→ₗ[K]K) (hφ : ∀ x, φ (A*ᵥx)=0) (hb : φ b=1)
    (hker : ∀ x, A*ᵥx=0→x j=0→x=0) : (A.adjugate*ᵥb) j≠0 := by
  let B := A.updateCol j b
  have Hz (x : ι→K) (hx : B*ᵥx=0) : x=0 := by
    have H := updateCol_mulVec_split A b x j
    change B*ᵥx=A*ᵥzeroSlot x j+x j•b at H
    rw [hx] at H
    have E := congrArg φ H
    simp only [map_zero,map_add,map_smul,hφ,hb,smul_eq_mul,zero_add,mul_one] at E
    have xj : x j=0 := E.symm
    have Hx : zeroSlot x j=x := by funext k; by_cases hk : k=j <;> simp [zeroSlot,hk,xj]
    rw [Hx,xj,zero_smul,add_zero] at H
    exact hker x H.symm xj
  have hbI : Function.Injective B.mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Hz
    rw [Matrix.mulVec_sub,hxy,sub_self]
  have hDet : B.det≠0 := ((Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hbI)).ne_zero
  rw [←Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply]
  exact hDet
#print axioms top_adjugate_nonzero_of_eval_kernel
end RR1296D4B2AdjugateTopCriterion

