import RR1296D4B2ActualRootIntegerEval
import RR1296D4B2ActualRootCProduct
import RR1296D4B2ActualNuCenterTrace
namespace RR1296D4B2ActualIntegralCProduct
open RR1296D4B2ActualRootIntegerEval RR1296D4B2ActualRootCProduct RR1296D4B2ActualCenteredOrderMul RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiBasis RR1296D4B2ActualNuCenterTrace AtlasD6OrderBridge AtlasSixBridge AtlasEmbed AtlasD6NuCombine AtlasD6ActualNorm AtlasMaskTensor D6Tag1DnormActual
variable {K O:Type*}[Field K][CharZero K][CommRing O]
lemma map_centerEval (f:O→+*K)(p:O)(z:Fin 4→O)(A:TapeInt):f (centerEval p z A)=centerEval (f p) (fun j=>f (z j)) A := by
  simp only [centerEval,map_sum,map_mul,piEval,centerMon,centerBits,map_intCast,map_pow,map_prod]
lemma actual_integral_C_product_field (v:Fin 137→ℤ)(u i:K)(hu:u^3=2)(hi:i^2= -1)(t:Nat→K)
 (ht:∀k,t k^2=evalWork (algebraMap ℚ K) u i hu hi ((normInputs (embed v)).2.1 k))(A:TapeInt)
 (hA:Cphysical v=centerEmbed (scalar (1/2:ℚ)) 4 (fun j=>intEnc (A j))) :
 centerEval (piRoot u i) (fun j=>(1+t j.val)/2) (UInteger v)*centerEval (piRoot u i) (fun j=>(1+t j.val)/2) A =
 (algebraMap ℚ K) ((AtlasRaw137.exactStart (embed v)).r*AtlasSix.rOf (actualOut (embed v))) := by
  let f:=evalWork (algebraMap ℚ K) u i hu hi
  have H:=rootCphysical_product v f t ht
  change (RR1296D4B2ActualRootEvaluationAdj.rootEval t ht 4).read (fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j))*(RR1296D4B2ActualRootEvaluationAdj.rootEval t ht 4).read (Cphysical v)=f (enc ((AtlasSix.rOf (actualN (embed v))) • AtlasSix.one6)) at H
  let read: (Fin 16→W)→K := (RR1296D4B2ActualRootEvaluationAdj.rootEval t ht 4).read
  have HU : read (fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j))=centerEval (piRoot u i) (fun j=>(1+t j.val)/2) (UInteger v) := (congrArg read (funext (encodeU_center v))).trans (actual_root_centered_integer_eval _ u i hu hi t ht _)
  have HC : read (Cphysical v)=centerEval (piRoot u i) (fun j=>(1+t j.val)/2) A := (congrArg read hA).trans (actual_root_centered_integer_eval _ u i hu hi t ht A)
  change read (fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j))*read (Cphysical v)=_ at H
  rw [HU,HC] at H
  change _=evalWork (algebraMap ℚ K) u i hu hi (scalar (AtlasSix.rOf (actualN (embed v)))) at H
  rw [evalWork_scalar,actual_norm_N] at H
  exact H
#print axioms map_centerEval
#print axioms actual_integral_C_product_field
end RR1296D4B2ActualIntegralCProduct

