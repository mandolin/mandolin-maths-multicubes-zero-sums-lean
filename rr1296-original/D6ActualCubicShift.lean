import D6ActualRegularSpecialize
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137
variable {K : Type*} [Field K] [CharZero K] [Infinite K]
theorem cubicForFact_coeff3 (R : K) (f : Fact K) : (cubicForFact R f).coeff 3=1 := by
  simp [cubicForFact,coeff_sub,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
theorem cubicForFact_degree (R : K) (f : Fact K) : (cubicForFact R f).natDegree=3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    have h3 : n≠3 := by omega
    simp [cubicForFact,coeff_sub,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X,mul_assoc,h0,h1,h2,h3,Ne.symm h0,Ne.symm h1,Ne.symm h2,Ne.symm h3]
  · simp [cubicForFact_coeff3]
theorem cubicForFact_monic (R : K) (f : Fact K) : (cubicForFact R f).Monic := by
  change (cubicForFact R f).leadingCoeff=1
  rw [leadingCoeff,cubicForFact_degree,cubicForFact_coeff3]
theorem cubicForFact_derivative_nz (R : K) (f : Fact K) : derivative (cubicForFact R f) ≠ 0 := by
  intro h
  have eq := congrArg (fun p : K[X]=>p.coeff 2) h
  norm_num [coeff_derivative,cubicForFact_coeff3] at eq
theorem cubic_shift_production (R t : K) (f : Fact K) :
    cubicForFact R f+C t=cubicForFact 1 (shiftedCombinedFact R t f) := by
  simp only [cubicForFact,shiftedCombinedFact,one_mul,map_sub]
  ring
theorem cubic_shift_is_sep (R t : K) (f : Fact K) (hs : (cubicForFact R f+C t).Splits)
    (ht : t∉badConstantShifts (cubicForFact R f)) :
    (cubicForFact 1 (shiftedCombinedFact R t f)).Separable := by
  rw [←cubic_shift_production]
  exact split_shift_separable _ _ (cubicForFact_derivative_nz R f)
    (by rw [cubic_shift_production]; exact (cubicForFact_monic _ _).ne_zero) hs ht
#print axioms cubic_shift_is_sep
end D6ActualJbase





