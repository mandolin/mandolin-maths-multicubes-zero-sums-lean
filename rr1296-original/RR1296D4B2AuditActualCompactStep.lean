import RR1296D4B2AuditSourceInverse
import RR1296D4B2AuditCompactTail
import RR1296D4B2PivotAuditTailScale
namespace RR1296D4B2AuditActualCompactStep
open RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotFourTrace RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra RR1296D4B2AuditFourUnits RR1296D4B2AuditSourceLift RR1296D4B2AuditSourceInverse RR1296D4B2AuditCompactTail RR1296D4B2PivotAuditTailScale
variable {f n:Nat}
set_option maxHeartbeats 1000000
lemma liftRaw_pivot_tail (R:RawM (f:=f) (n:=n))(t k r:Fin f)(j c:Fin n)
 (hR:∀r c,goodRaw (R r c))(hP:fourGood (R k j))(hr:t<r):
 liftRaw (rawPivot R t k j r c)=
 fourSub (liftRaw (rawSwap R t k r c)) (fourMul (liftRaw (rawSwap R t k r j))
  (fourMul (liftRaw (rawSwap R t k t c)) (liftRaw (sourceInv (rawSwap R t k t j))))):=by
 let B:Fin f→Fin n→Raw:=rawSwap R t k
 have hB:∀r c,goodRaw (B r c):=by intro r c;exact hR _ _
 have hb:B t j=R k j:=by simp [B,rawSwap]
 have hp:fourGood (B t j):=hb.symm ▸ hP
 have hinv:goodRaw (sourceInv (B t j)):=sourceInv_good _ (hB t j) (fourGood_norm _ hp)
 have hne:r≠t:=Ne.symm (ne_of_lt hr)
 change liftRaw (rawClear (rawScale B t j) t j r c)=_
 simp only [rawClear,rawScale,if_neg hne,if_pos rfl,if_true]
 change liftRaw (B r c-fastMul (B r j) (fastMul (B t c) (sourceInv (B t j))))=fourSub (liftRaw (B r c)) (fourMul (liftRaw (B r j)) (fourMul (liftRaw (B t c)) (liftRaw (sourceInv (B t j)))))
 rw [liftRaw_sub _ _ (hB r c) (goodRaw_mul _ _ (hB r j) (goodRaw_mul _ _ (hB t c) hinv)),
     liftRaw_mul _ _ (hB r j) (goodRaw_mul _ _ (hB t c) hinv),
     liftRaw_mul _ _ (hB t c) hinv]
lemma actual_audit_tail_step (R:RawM (f:=f) (n:=n))(t k r:Fin f)(j c:Fin n)(s:Four)
 (hR:∀r c,goodRaw (R r c))(hP:fourGood (R k j))(hr:t<r):
 fourSub (fourMul (fourMul s (liftRaw (rawSwap R t k t j))) (fourMul s (liftRaw (rawSwap R t k r c))))
 (fourMul (fourMul s (liftRaw (rawSwap R t k r j))) (fourMul s (liftRaw (rawSwap R t k t c))))=
 fourMul (fourMul (fourMul s s) (liftRaw (R k j))) (liftRaw (rawPivot R t k j r c)):=by
 rw [liftRaw_pivot_tail R t k r j c hR hP hr]
 have E:rawSwap R t k t j=R k j:=by simp [rawSwap]
 rw [E]
 exact compact_tail_step s _ _ _ _ _ (liftRaw_inverse _ (hR k j) hP)
lemma compact_actual_pivot_unit (s:Four)(a:Raw)(h:allUnits (fourMul s (liftRaw a))=true):fourGood a:=
 (liftFour_units a).mp (units_mul_right _ _ h)
lemma compact_actual_skip (s:Four)(a:Raw)(hs:allUnits s=true):
 (fourMul s (liftRaw a)).plus=0↔RR1296D4B2MasterModSample.modRaw a=0:=by
 rw [units_canonical_zero _ _ hs]
 change (liftFour (RR1296D4B2ActualPivotScalarReduction.reduceRaw a)).plus=0↔_
 rw [liftFour_plus]
#print axioms actual_audit_tail_step
#print axioms compact_actual_pivot_unit
#print axioms compact_actual_skip
end RR1296D4B2AuditActualCompactStep


