import D6ActualSplitQuots
import D6ActualResidualSplitZero
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
theorem spectralFactCap {I : Type*} [Fintype I] [DecidableEq I] (s : I→K) :
    (allFactors (fun a=>linearRev (s a))).natDegree≤Fintype.card I := by
  unfold allFactors
  simpa using (omitted_deg s Finset.univ)
theorem generic_slice_residual_zero {I : Type*} [Fintype I] [DecidableEq I]
    (hI : Fintype.card I=81) (s w t : I→K) (i : Nat) :
    let F := fun a=>linearRev (s a)
    let W := fun a=>C (w a)
    let T := fun a=>C (t a)
    let A := laneAt F W T
    let U := allFactors F
    prodResidual (A 1).coeff (A 1).coeff (A 0).coeff (A 2).coeff U.coeff i=0 ∧
    prodResidual (A 1).coeff (A 2).coeff (A 0).coeff (A 3).coeff U.coeff i=0 := by
  let F := fun a=>linearRev (s a)
  let W := fun a=>C (w a)
  let T := fun a=>C (t a)
  let A := laneAt F W T
  let U := allFactors F
  let q1 := spectralWitness F (fun a=>W a*T a) (fun a=>W a*T a) W (fun a=>W a*T a^2)
  let q2 := spectralWitness F (fun a=>W a*T a) (fun a=>W a*T a^2) W (fun a=>W a*T a^3)
  have h := two_extra_exact F W T
  have h1 : A 1*A 1-A 0*A 2=U*q1 := by
    simpa only [A,U,q1,laneAt,pow_one,pow_zero,mul_one,pow_two] using h.1
  have h2 : A 1*A 2-A 0*A 3=U*q2 := by
    simpa only [A,U,q2,laneAt,pow_one,pow_zero,mul_one] using h.2
  have hU : U.natDegree≤81 := by simpa [U,hI] using spectralFactCap s
  have h0 : U.coeff 0=1 := by
    simpa only [newtonProduct,Pi.neg_apply,neg_neg,U,F] using newtonProduct_zero (-s)
  have hA (j : Nat) : (A j).natDegree≤80 := by
    simpa only [A,laneAt,F,W,T,←map_pow,←map_mul,hI] using
      spectral_omit_deg s (fun a=>w a*t a^j)
  have hQ1 : q1.natDegree≤79 := by
    simpa only [q1,F,W,T,←map_pow,←map_mul,hI] using
      spectral_omit2_deg s (fun a=>w a*t a) (fun a=>w a*t a) w (fun a=>w a*t a^2)
  have hQ2 : q2.natDegree≤79 := by
    simpa only [q2,F,W,T,←map_pow,←map_mul,hI] using
      spectral_omit2_deg s (fun a=>w a*t a) (fun a=>w a*t a^2) w (fun a=>w a*t a^3)
  exact ⟨bounded_true_quot_residual_zero _ _ _ _ _ _ h1 h0 (hA _) (hA _) (hA _) (hA _) hU hQ1 i,
    bounded_true_quot_residual_zero _ _ _ _ _ _ h2 h0 (hA _) (hA _) (hA _) (hA _) hU hQ2 i⟩
#print axioms generic_slice_residual_zero
end D6ActualJbase


