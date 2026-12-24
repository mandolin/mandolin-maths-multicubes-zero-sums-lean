import RR1296D4B2AuditFourAlgebra
import RR1296D4B2AuditSourceLift
namespace RR1296D4B2AuditSourceInverse
open RR1296D4B2ActualPivotScalarReduction RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2ActualRawPivotGood RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualPivotReduction RR1296D4B2ActualPivotFourTrace RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourArithmetic RR1296D4B2AuditSourceLift
deriving instance DecidableEq for Four
set_option maxHeartbeats 1400000
lemma fastMul_div (a b:Raw)(s:ℚ):fastMul a (fun k=>b k/s)=(fun k=>fastMul a b k/s):=by
 funext k
 fin_cases k <;> simp [fastMul,mul3,lo,hi,div_eq_mul_inv] <;> ring
lemma sourceInv_raw (a:Raw)(hn:sourceN a≠0):fastMul a (sourceInv a)=ratRaw 1:=by
 unfold sourceInv
 rw [fastMul_div,sourceAdj_raw]
 funext k
 by_cases h:k=0 <;> simp [ratRaw,h,hn]
lemma liftRaw_one : liftRaw (ratRaw 1)=oneF:=by
 unfold liftRaw liftFour reduceRaw ratRaw oneF
 congr <;> decide +kernel
lemma liftRaw_inverse (a:Raw)(ha:goodRaw a)(h:fourGood a):
 fourMul (liftRaw a) (liftRaw (sourceInv a))=oneF:=by
 have hM:=fourGood_norm a h
 have hmod:modRat (sourceN a)≠0:=by rw [sourceNorm_reduce a ha];exact hM
 have hn:sourceN a≠0:=by intro hz;rw [hz,RR1296D4B2SourceLocalRatInv.modRat_zero] at hmod;exact hmod rfl
 rw [←liftRaw_mul _ _ ha (sourceInv_good a ha hM),sourceInv_raw a hn,liftRaw_one]
#print axioms sourceInv_raw
#print axioms liftRaw_inverse
end RR1296D4B2AuditSourceInverse


