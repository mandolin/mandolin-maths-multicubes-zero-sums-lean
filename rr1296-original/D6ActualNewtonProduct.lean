import D6ActualExtraMoments
import D6FSpectrum
import Mathlib.Algebra.Polynomial.Derivative
set_option linter.all false
namespace D6ActualJbase
open Polynomial
open GammaActualRawAST.Cof137.Spectrum
variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
noncomputable def newtonProduct (s : I → K) : K[X] :=
  allFactors fun j => linearRev (-s j)
theorem newtonProduct_zero (s : I→K) : (newtonProduct s).coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (evalRingHom 0) (∏ j,linearRev (-s j)) = 1
  rw [map_prod]
  simp [linearRev]
theorem newtonProduct_derivative (s : I→K) :
    derivative (newtonProduct s) =
      spectralWeighted (fun j=>linearRev (-s j)) (fun j=>C (s j)) := by
  unfold newtonProduct allFactors
  rw [derivative_prod_finset]
  unfold spectralWeighted omitOne
  apply Finset.sum_congr rfl
  intro j _
  have hd : derivative (linearRev (-s j)) = C (s j) := by
    unfold linearRev
    rw [derivative_sub,derivative_one,derivative_C_mul,derivative_X,mul_one,zero_sub,map_neg,neg_neg]
  rw [hd,mul_comm]
theorem newtonProduct_coeff_step (s : I→K) (n : Nat) :
    (newtonProduct s).coeff (n+1) * (n+1 : Nat) =
      ∑ t : Fin (n+1), (newtonProduct s).coeff (n-t.val) *
        (∑ j, s j^(t.val+1)) * (-1:K)^t.val := by
  simp only [Nat.cast_add,Nat.cast_one]
  rw [←coeff_derivative,newtonProduct_derivative,spectral_moments_coeff]
  apply Finset.sum_congr rfl
  intro t _
  have e : (∑ j, s j * (-s j)^t.val) = (∑ j, s j^(t.val+1)) * (-1:K)^t.val := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_pow,pow_succ]
    ring
  rw [e]
  unfold newtonProduct
  ring
theorem physical_newton_e (R : K) (tr : Nat→Pair K) (s : I→K)
    (htr : ∀ n, tot R (tr n)=∑ j, s j^n) (n : Nat) :
    tot R (newtonReg R tr n)=(newtonProduct s).coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [newtonReg]; simp [tot,newtonProduct_zero]
    | succ n =>
      rw [actual_newtonReg_read _ _ _ (by omega),actual_paired_newton_step]
      have e (j : Fin (n+1)) :
          tot R (newtonReg R tr (n+1-(j.val+1)))=(newtonProduct s).coeff (n-j.val) := by
        rw [ih _ (by omega)]
        congr 1
        omega
      simp only [e,htr]
      rw [←newtonProduct_coeff_step]
      have hn : ((n+1 : Nat):K) ≠ 0 := by exact_mod_cast (show n+1≠0 by omega)
      exact mul_div_cancel_right₀ _ hn
#print axioms physical_newton_e
end D6ActualJbase



