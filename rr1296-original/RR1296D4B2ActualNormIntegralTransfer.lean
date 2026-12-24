import RR1296D4B2ActualCenteredResidueMat
namespace RR1296D4B2ActualNormIntegralTransfer
open RR1296D4B2ActualCenteredResidueMat RR1296D4B2ActualCenteredOrderBasis RR1296D4B2ActualCenteredOrderMul Matrix Module AtlasMaskTensor
variable {O K:Type*}[CommRing O][Field K][CharZero K][Algebra ℚ K]
lemma actual_center_norm_integral_transfer (f:O→+*K)(B:Basis (Fin 16×Fin 6) ℤ O)(Bq:Basis (Fin 16×Fin 6) ℚ K)
 (hB:∀i,f (B i)=Bq i)(p:O)(z:Fin 4→O)(hP:∀i,B i=p^i.2.val*centerMon z i.1)(hp:p^6+2*p^3+2=0)
 (s:Fin 4→ℤ)(hz:∀j,z j^2=z j+s j)(A:TapeInt):((Algebra.norm ℤ (centerEval p z A):ℤ):ℚ)=Algebra.norm ℚ (f (centerEval p z A)) := by
   rw [←centerMat_norm B p z hP hp s hz A]
   have H:=congrArg Matrix.det (actual_center_matrix_reduction f B Bq hB p z hP hp s hz A)
   rw [←RingHom.map_det,LinearMap.det_toMatrix,←Algebra.norm_apply] at H
   exact H
#print axioms actual_center_norm_integral_transfer
end RR1296D4B2ActualNormIntegralTransfer
