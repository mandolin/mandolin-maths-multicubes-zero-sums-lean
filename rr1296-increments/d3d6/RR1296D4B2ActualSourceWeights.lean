import RR1296D4B2ActualSpectralHi
namespace RR1296D4B2ActualSourceWeights
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum RR1296D4B2ActualSpectralWitness RR1296D4B2ActualSpectralHi
open scoped BigOperators
variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
/-- Actual weightedTape at C=1, using prior proven source power tape. -/
theorem actual_U_weighted (r:K) (p : Nat→R) :
    (∑ j : Fin 82,(en r j.val*(1:K)^(81-j.val)) • p j.val)=p 0+p 1 := by
  simp_rw [en_closed]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,one_pow,mul_one,if_pos (show (0:Nat)≤1 by omega),if_pos (show (1:Nat)≤1 by omega),one_smul]
  have H : (∑ j : Fin 80,(if j.val+1+1≤1 then (1:K) else 0) • p (j.val+1+1))=0 := by
    apply Finset.sum_eq_zero
    intro j _; rw [if_neg (by omega),zero_smul]
  change p 0 + (p 1 + (∑ j : Fin 80,(if j.val+1+1≤1 then (1:K) else 0) • p (j.val+1+1))) = p 0+p 1
  rw [H,add_zero]
theorem actual_Ut_weighted (r:K) (p : Nat→R) :
    (∑ j : Fin 82,((newtonReg r (trace4 r fs) j.val).hi*(1:K)^(81-j.val)) • p j.val)=0 := by simp [actual_e_hi_zero]
theorem actual_W_weighted (r:K) (i:Fin 5) (p:Nat→R) :
    (∑ j : Fin 81,(physicalW r fs i j*(1:K)^(80-j.val)) • p j.val)= -p 1 := by
  simp_rw [actual_W_closed]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,one_pow,mul_one,zero_ne_one,if_false,if_true,zero_smul,neg_smul,one_smul,zero_add]
  have H : (∑ j:Fin 79,(if j.val+1+1=1 then (-1:K) else 0) • p (j.val+1+1))=0 := by
    apply Finset.sum_eq_zero
    intro j _;rw [if_neg (by omega),zero_smul]
  change -p 1 + (∑ j : Fin 79,(if j.val+1+1=1 then (-1:K) else 0) • p (j.val+1+1)) = -p 1
  rw [H,add_zero]
#print axioms actual_U_weighted
#print axioms actual_Ut_weighted
#print axioms actual_W_weighted
end RR1296D4B2ActualSourceWeights
