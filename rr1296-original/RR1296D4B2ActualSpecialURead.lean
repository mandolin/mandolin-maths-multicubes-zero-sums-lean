import RR1296D4B2ActualSpecialWRootTape
import RR1296D4B2ActualCenteredOrderMul
namespace RR1296D4B2ActualSpecialURead
open RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRawWitnessStart RR1296D4B2ActualSpecialWRootTape RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiOrderMul RR1296D4B2ActualSpectralWitness RR1296D4B2ActualSpectralHi RR1296D4B2ActualSourceWeights AtlasRaw137 AtlasCofSpectral AtlasEmbed AtlasMaskTensor AtlasIntegralBasis D6Tag1DnormActual GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
open scoped BigOperators
variable {O:Type*}[CommRing O]
lemma centerEval_add (p:O)(z:Fin 4→O)(A B:TapeInt):centerEval p z (A+B)=centerEval p z A+centerEval p z B := by
 unfold centerEval
 simp [Pi.add_apply,piEval_add,add_mul,Finset.sum_add_distrib]
lemma centerEval_zero (p:O)(z:Fin 4→O):centerEval p z 0=0 := by simp [centerEval,piEval]
lemma centerEval_neg (p:O)(z:Fin 4→O)(A:TapeInt):centerEval p z (-A)= -centerEval p z A := by
 have H:=centerEval_add p z A (-A)
 rw [add_neg_cancel,centerEval_zero] at H
 linear_combination -H
lemma centerMon_zero (z:Fin 4→O):centerMon z 0=1 := by simp [centerMon,centerBits,bit]
lemma centerEval_unit (p:O)(z:Fin 4→O):centerEval p z unitInt=1 := by
 unfold centerEval unitInt
 rw [Finset.sum_eq_single 0]
 · simp [piEval_one,centerMon_zero]
 · intro j _ hj; simp [hj,piEval]
 · simp
lemma actual_eArray_special (v:Fin 137→ℤ)(hf:rawF (embed v) (exactStart (embed v)).r=fs)(j:Fin 82):eArray v j=if j.val≤1 then 1 else 0 := by
 have H:=eArray_exact v j
 rw [←r_exact v,srcE_special _ _ hf] at H
 split_ifs at H ⊢ <;> exact_mod_cast H
lemma actual_UInteger_eval (v:Fin 137→ℤ)(hg:gammaInt v=1)(hl:rhoInt v=rInt v*v 136)(hf:rawF (embed v) (exactStart (embed v)).r=fs)
 (p:O)(hp:p^6+2*p^3+2=0)(z:Fin 4→O)(hz:∀j,z j^2=z j+sigmaInt v j):
 centerEval p z (UInteger v)=1+centerEval p z (newA v) := by
 have hc:cInt v=1 := by unfold cInt;rw [hg,hl];simp
 unfold UInteger evInt intPowers
 simp_rw [actual_eArray_special v hf,hc,hg,one_smul,one_pow,mul_one]
 rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
 simp only [Fin.val_zero,Fin.val_succ,if_pos (show (0:Nat)≤1 by omega),if_pos (show (1:Nat)≤1 by omega),one_smul]
 have H:(∑ j:Fin 80,(if j.val+1+1≤1 then (1:ℤ) else 0) • powersInt (sigmaInt v) (newA v) (j.val+1+1))=0 := by
    apply Finset.sum_eq_zero;intro j _;rw [if_neg (by omega),zero_smul]
 rw [H,add_zero,centerEval_add]
 change centerEval p z unitInt+centerEval p z (centerConvInt (sigmaInt v) unitInt (newA v))=_
 rw [centerEval_mul p hp (sigmaInt v) z hz,centerEval_unit,one_mul]
lemma centerMon_mark (z:Fin 4→O)(j:Fin 4):centerMon z (D6ActualJbase.mark j)=z j := by fin_cases j <;> simp [centerMon,centerBits,bit,D6ActualJbase.mark,Fin.prod_univ_succ,Nat.testBit]
lemma actual_rootInt_eval (p:O)(z:Fin 4→O)(j:Fin 4):centerEval p z (rootInt j)=2*z j-1 := by
 unfold centerEval rootInt
 simp_rw [piEval_smul,piEval_one,mul_one]
 have hj:D6ActualJbase.mark j≠0 := by revert j;decide +kernel
 have hw (k:Fin 16): (rootWeight j k:O)=(if k=D6ActualJbase.mark j then (2:O) else 0)-(if k=0 then 1 else 0) := by unfold rootWeight; split_ifs <;> simp_all
 simp_rw [hw,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rw [centerMon_mark,centerMon_zero,mul_one]
#print axioms actual_UInteger_eval
#print axioms actual_rootInt_eval
end RR1296D4B2ActualSpecialURead




