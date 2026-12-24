import D6ActualAllResidual
import D6ActualTapePoly
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
noncomputable def actualSremTrue (a b c d e : Nat→K) : K[X] :=
  tapePoly 79 (sremTape (fun n=>conv (truncated 80 a) (truncated 80 b) n -
    conv (truncated 80 c) (truncated 80 d) n) e)
theorem actual_two_srem_quotients (R : K) (fs : Fin 4→Fact K) (j : Fin 4) :
    let E := fun n=>tot R (newtonReg R (trace4 R fs) n)
    let W := fun m=>physicalExtraShift R fs (shAt j m)
    let T := fun m=>tapePoly 80 (W m)
    T 1*T 1-T 0*T 2=tapePoly 81 E * actualSremTrue (W 1) (W 1) (W 0) (W 2) E ∧
    T 1*T 2-T 0*T 3=tapePoly 81 E * actualSremTrue (W 1) (W 2) (W 0) (W 3) E := by
  exact ⟨actual_residual_quot_as_poly _ _ _ _ _ (fun i=>(actual_two_residual_zero R fs j i).1),
    actual_residual_quot_as_poly _ _ _ _ _ (fun i=>(actual_two_residual_zero R fs j i).2)⟩
#print axioms actual_two_srem_quotients
end D6ActualJbase

