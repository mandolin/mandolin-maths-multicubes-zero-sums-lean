import RR1296D4B2ActualPiRead
import RR1296D4B2ActualCenteredRootSum
namespace RR1296D4B2ActualRootIntegerEval
open RR1296D4B2ActualPiRead RR1296D4B2ActualPiBasis RR1296D4B2ActualCenteredRootRead RR1296D4B2ActualCenteredRootSum RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualRootEvaluationAdj AtlasD6OrderBridge AtlasSixBridge AtlasMaskTensor D6Tag1DnormActual
variable {K:Type*}[Field K][CharZero K]
lemma actual_root_centered_integer_eval (d:Nat→W)(u i:K)(hu:u^3=2)(hi:i^2= -1)(t:Nat→K)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ K) u i hu hi (d k))(A:TapeInt):
 (rootEval t ht 4).read (centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j)))=
 centerEval (piRoot u i) (fun j=>(1+t j.val)/2) A := by
 rw [actual_center_root_read,centerReadTape_four]
 unfold centerEval
 simp_rw [evalWork_scalar,actual_intEnc_piEval]
 have H: (algebraMap ℚ K) (1/2)= (1/2:K) := by simp
 simp_rw [H,div_eq_mul_inv]
 ring_nf
#print axioms actual_root_centered_integer_eval
end RR1296D4B2ActualRootIntegerEval
