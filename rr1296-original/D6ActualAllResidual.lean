import D6ActualAllResidualClosed
import D6ActualPhysicalResidualMap
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K] [CharZero K]
theorem actual_two_residual_zero (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (i : Nat) :
    let E := fun n=>tot R (newtonReg R (trace4 R fs) n)
    let W := fun m=>physicalExtraShift R fs (shAt j m)
    prodResidual (W 1) (W 1) (W 0) (W 2) E i=0 ∧ prodResidual (W 1) (W 2) (W 0) (W 3) E i=0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hm := two_residual_zero_in_closed (φ R) (fun k=>mapFact φ (fs k)) j i
  refine ⟨?_,?_⟩
  · apply φ.injective
    rw [map_zero,actualPhysicalResidual_map φ R fs j 1 1 0 2 i]
    exact hm.1
  · apply φ.injective
    rw [map_zero,actualPhysicalResidual_map φ R fs j 1 2 0 3 i]
    exact hm.2
#print axioms actual_two_residual_zero
end D6ActualJbase

