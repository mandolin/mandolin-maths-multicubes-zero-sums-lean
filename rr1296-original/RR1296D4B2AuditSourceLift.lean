import RR1296D4B2AuditFourHom
namespace RR1296D4B2AuditSourceLift
open RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2ActualPivotScalarReduction RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotReduction RR1296D4B2PivotAuditNormFactors RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourHom RR1296D4B2SourceLocalRatInv
def liftRaw (a:Raw):Four:=liftFour (reduceRaw a)
lemma reduceRaw_sub_nat (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):
 reduceRaw (a-b)=reduceRaw a-reduceRaw b:=by
 funext k
 exact modRat_sub _ _ (ha k) (hb k)
lemma gm6_m6 (a b:Fin 6→Sample):gm6 a b=m6 a b:=rfl
lemma liftRaw_mul (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):
 liftRaw (fastMul a b)=fourMul (liftRaw a) (liftRaw b):=by
 unfold liftRaw
 have H:reduceRaw (fastMul a b)=gm6 (reduceRaw a) (reduceRaw b):=by funext k;exact reduceRaw_mul a b ha hb k
 rw [H,gm6_m6,lift_mul]
lemma liftRaw_sub (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):
 liftRaw (a-b)=fourSub (liftRaw a) (liftRaw b):=by
 unfold liftRaw
 rw [reduceRaw_sub_nat a b ha hb, lift_sub]
#print axioms liftRaw_mul
#print axioms liftRaw_sub
end RR1296D4B2AuditSourceLift

