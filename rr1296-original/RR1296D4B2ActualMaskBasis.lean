import RR1296D4B2ActualPiBasis
namespace RR1296D4B2ActualMaskBasis
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
def oldMask (t0 t1 t2 t3 : K) : Fin 16→K := ![1,t0,t1,t0*t1,t2,t0*t2,t1*t2,t0*t1*t2,t3,t0*t3,t1*t3,t0*t1*t3,t2*t3,t0*t2*t3,t1*t2*t3,t0*t1*t2*t3]
def maskWeight : Fin 16→ℕ := ![0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4]
def maskSubset (k j : Fin 16) : Prop := k.val &&& j.val = k.val
instance (k j : Fin 16) : Decidable (maskSubset k j) := inferInstanceAs (Decidable (k.val &&& j.val=k.val))
noncomputable def newMask (t0 t1 t2 t3 : K) (j : Fin 16) := oldMask ((1+t0)/2) ((1+t1)/2) ((1+t2)/2) ((1+t3)/2) j
set_option maxHeartbeats 2000000 in
theorem actual_mask_basis_one (t0 t1 t2 t3 : K) (j : Fin 16) :
    newMask t0 t1 t2 t3 j=∑ k : Fin 16, if maskSubset k j then oldMask t0 t1 t2 t3 k/(2:K)^(maskWeight j) else 0 := by
  fin_cases j <;> norm_num [newMask,oldMask,maskWeight,maskSubset,Fin.sum_univ_succ] <;> simp (config := {decide := true}) <;> ring
noncomputable def actualMaskOldCoeff (z : Fin 16→K) (k : Fin 16) : K :=
  ∑ j : Fin 16, if maskSubset k j then z j/(2:K)^(maskWeight j) else 0
theorem actual_mask_basis_all (z : Fin 16→K) (t0 t1 t2 t3 : K) :
    (∑ j : Fin 16,z j*newMask t0 t1 t2 t3 j)=∑ k : Fin 16,actualMaskOldCoeff z k*oldMask t0 t1 t2 t3 k := by
  simp_rw [actual_mask_basis_one,actualMaskOldCoeff,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : maskSubset i j <;> simp [h] <;> ring
def actualDA : ℕ := 12*16*96^4*1000
theorem source_DA_divisible (j : Fin 16) : 2^(maskWeight j+1)∣actualDA := by fin_cases j <;> decide
theorem actual_mask_cleared_coefficient (a : ℤ) (j : Fin 16) :
    ((a:K)*((actualDA / 2^(maskWeight j+1):ℕ):K))/(actualDA:K) = (a:K)/(2:K)^(maskWeight j+1) := by
  have hd := source_DA_divisible j
  have hDA : (actualDA:K)≠0 := by norm_num [actualDA]
  have hp : (2:K)^(maskWeight j+1)≠0 := pow_ne_zero _ (by norm_num)
  have E : (((actualDA / 2^(maskWeight j+1):ℕ):K))*(2:K)^(maskWeight j+1)=(actualDA:K) := by exact_mod_cast Nat.div_mul_cancel hd
  field_simp
  linear_combination (a:K)*E
#print axioms actual_mask_basis_all
#print axioms actual_mask_cleared_coefficient
end RR1296D4B2ActualMaskBasis

