import D6ActualRegularTwoResidual
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem two_residual_zero_in_closed (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (i : Nat) :
    let E := fun n=>tot R (newtonReg R (trace4 R fs) n)
    let W := fun m=>physicalExtraShift R fs (shAt j m)
    prodResidual (W 1) (W 1) (W 0) (W 2) E i=0 ∧ prodResidual (W 1) (W 2) (W 0) (W 3) E i=0 := by
  have reg (t : K) (ht : ∀ k, t ∉ badConstantShifts (cubicForFact R (fs k))) :=
    regular_two_residual_zero 1 (fun k=>shiftedCombinedFact R t (fs k)) j i
      (fun k=>IsAlgClosed.splits _) (fun k=>cubic_shift_is_sep R t (fs k) (IsAlgClosed.splits _) (ht k))
  exact ⟨actualResidual_zero_of_regular R fs j 1 1 0 2 i (fun t h=>(reg t h).1),
    actualResidual_zero_of_regular R fs j 1 2 0 3 i (fun t h=>(reg t h).2)⟩
#print axioms two_residual_zero_in_closed
end D6ActualJbase

