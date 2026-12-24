import D6FSpectrum
import D6ActualSpectralDeform
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {A B : Type*} [CommRing A] [CommRing B]
def ringNewton (invN tr : Nat→A) (i : Nat) : A :=
  if h : i=0 then 1 else
    (∑ j : Fin i, ringNewton invN tr (i-(j.val+1))*tr (j.val+1)*(-1:A)^j.val)*invN i
termination_by i
decreasing_by omega
theorem ringNewton_map (φ : A→+*B) (invN tr : Nat→A) (i : Nat) :
    φ (ringNewton invN tr i)=ringNewton (φ∘invN) (φ∘tr) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [ringNewton,ringNewton]
    by_cases h : i=0
    · simp [h]
    · simp only [h,if_false,dite_false,map_mul,map_sum,map_pow,map_neg,map_one,Function.comp_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ih _ (by omega)]
theorem ringNewton_matches [Field K] (R : K) (tr : Nat→Pair K) (i : Nat) :
    ringNewton (fun n=>(n:K)⁻¹) (fun n=>tot R (tr n)) i=tot R (newtonReg R tr i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i=0
    · subst i
      rw [ringNewton,newtonReg]
      simp [tot]
    · rw [ringNewton,actual_newtonReg_read _ _ _ h,actual_paired_newton_step]
      simp only [h,if_false,dite_false,div_eq_mul_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [ih _ (by omega)]
#print axioms ringNewton_map
#print axioms ringNewton_matches
end D6ActualJbase




