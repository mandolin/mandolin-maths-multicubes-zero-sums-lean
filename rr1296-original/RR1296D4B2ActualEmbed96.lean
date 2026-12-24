import RR1296D4B2ActualMaskBasis
namespace RR1296D4B2ActualEmbed96
open RR1296D4B2ActualPiBasis RR1296D4B2ActualMaskBasis
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
def k2Vec {R : Type*} [Ring R] (v : Fin 6→R) : Fin 6→R :=
  ![2*(v 0-v 3),-2*v 5,v 1-2*v 4,2*v 3,2*(v 2-v 5),v 1]
noncomputable def piCombo (u i : K) (v : Fin 6→K) : K :=
  ∑ k : Fin 6,v k*(piRoot u i)^k.val
def oldKBase (u i : K) : Fin 6→K := ![1,u,u^2,i,i*u,i*u^2]
noncomputable def oldKCombo (u i : K) (v : Fin 6→K) : K := ∑ k : Fin 6,v k*oldKBase u i k
theorem actual_k2_combo (u i : K) (hu : u^3=2) (hi : i^2= -1) (v : Fin 6→K) :
    oldKCombo u i (k2Vec v)=2*piCombo u i v := by
  have H := actual_pi_six_to_old u i (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) hu hi
  unfold oldKCombo piCombo oldKBase k2Vec
  simp [Fin.sum_univ_succ,pow_zero,pow_one]
  linear_combination -H
noncomputable def actualEmbeddedMaskField (a : Fin 16→Fin 6→K) (k : Fin 16) (l : Fin 6) : K :=
  ∑ j : Fin 16, if maskSubset k j then k2Vec (a j) l/(2:K)^(maskWeight j+1) else 0
theorem actual_embedded_mask_combo (u i : K) (hu : u^3=2) (hi : i^2= -1) (a : Fin 16→Fin 6→K) (k : Fin 16) :
    oldKCombo u i (actualEmbeddedMaskField a k)=actualMaskOldCoeff (fun j=>piCombo u i (a j)) k := by
  unfold oldKCombo actualEmbeddedMaskField actualMaskOldCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : maskSubset k j
  · simp only [h,if_true]
    have E : (∑ l : Fin 6,k2Vec (a j) l/(2:K)^(maskWeight j+1)*oldKBase u i l)=oldKCombo u i (k2Vec (a j))/(2:K)^(maskWeight j+1) := by
      unfold oldKCombo
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _; ring
    rw [E,actual_k2_combo u i hu hi,pow_succ]
    field_simp
  · simp [h]
theorem actual_embed96_all (u i t0 t1 t2 t3 : K) (hu : u^3=2) (hi : i^2= -1) (a : Fin 16→Fin 6→K) :
    (∑ j : Fin 16,piCombo u i (a j)*newMask t0 t1 t2 t3 j)=
      ∑ k : Fin 16,oldKCombo u i (actualEmbeddedMaskField a k)*oldMask t0 t1 t2 t3 k := by
  rw [actual_mask_basis_all]
  simp_rw [actual_embedded_mask_combo u i hu hi a]
def actualEmbeddedMaskInt (a : Fin 16→Fin 6→ℤ) (k : Fin 16) (l : Fin 6) : ℤ :=
  ∑ j : Fin 16, if maskSubset k j then k2Vec (a j) l * (actualDA / 2^(maskWeight j+1):ℕ) else 0
theorem actual_embed96_int_coeff_read (a : Fin 16→Fin 6→ℤ) (k : Fin 16) (l : Fin 6) :
    ((actualEmbeddedMaskInt a k l:ℤ):K)/(actualDA:K)=actualEmbeddedMaskField (fun j i=>(a j i:K)) k l := by
  unfold actualEmbeddedMaskInt actualEmbeddedMaskField
  rw [Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : maskSubset k j
  · simp only [h,if_true,Int.cast_mul,Int.cast_natCast,←div_eq_mul_inv]
    have E := actual_mask_cleared_coefficient (K:=K) (k2Vec (a j) l) j
    rw [E]
    congr 1
    fin_cases l <;> simp [k2Vec]
  · simp [h]
#print axioms actual_embed96_all
#print axioms actual_embed96_int_coeff_read
end RR1296D4B2ActualEmbed96

