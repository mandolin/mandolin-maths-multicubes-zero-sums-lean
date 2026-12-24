import D6ActualSplitResidualZero
import D6ActualProductionRoots
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K] [Infinite K]
theorem regular_two_residual_zero (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (i : Nat)
    (hs : ∀ j,(cubicForFact R (fs j)).Splits) (hsep : ∀ j,(cubicForFact R (fs j)).Separable) :
    let E := fun n=>tot R (newtonReg R (trace4 R fs) n)
    let W := fun m=>physicalExtraShift R fs (shAt j m)
    prodResidual (W 1) (W 1) (W 0) (W 2) E i=0 ∧ prodResidual (W 1) (W 2) (W 0) (W 3) E i=0 := by
  classical
  choose t hI hc hB hA using (fun k=>split_production_roots R (fs k) (hs k) (hsep k))
  have cardJ : Fintype.card JointRoots = 81 := by norm_num [JointRoots,Fintype.card_fun]
  have h := generic_slice_residual_zero cardJ (jointRho t) (jointWeight (fun k=>blockWeight (t k)))
      (fun a=>t j (a j)) i
  have hW (m : Nat) : (lanePoly t j m).coeff = physicalExtraShift R fs (shAt j m) := by
    funext n; exact lanePoly_coeff_actual R fs t hc hB hA hI j m n
  have hE : (jointE t).coeff = fun n=>tot R (newtonReg R (trace4 R fs) n) := by
    funext n; exact (physical_newton_81 R fs t hc hB hA n).symm
  change prodResidual (lanePoly t j 1).coeff (lanePoly t j 1).coeff (lanePoly t j 0).coeff (lanePoly t j 2).coeff (jointE t).coeff i=0 ∧
    prodResidual (lanePoly t j 1).coeff (lanePoly t j 2).coeff (lanePoly t j 0).coeff (lanePoly t j 3).coeff (jointE t).coeff i=0 at h
  rwa [hW,hW,hW,hW,hE] at h
#print axioms regular_two_residual_zero
end D6ActualJbase

