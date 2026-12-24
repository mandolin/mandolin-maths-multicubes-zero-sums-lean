import RR1296D4B2ActualPiOrderMul
import RR1296D4B2ActualPiBasis
import D6CleanQBase
namespace RR1296D4B2ActualPiRead
open RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis AtlasD6OrderBridge AtlasSixBridge AtlasIntegralBasis AtlasD6PhysicalRead
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {K:Type*}[Field K][CharZero K]
lemma actual_intEnc_piEval (u i:K)(hu:u^3=2)(hi:i^2= -1)(a:Fin 6→ℤ) :
 evalWork (algebraMap ℚ K) u i hu hi (intEnc a)=piEval (piRoot u i) a := by
  obtain ⟨h2,h3,h4,h5⟩:=pi_power_identities u i hu hi
  rw [intEnc,evalWork_enc]
  simp [pack6,Six.map,eval6,eval3,old,castVec,k2,piEval,Fin.sum_univ_succ]
  rw [h2,h3,h4,h5]
  unfold piRoot
  ring
#print axioms actual_intEnc_piEval
end RR1296D4B2ActualPiRead
