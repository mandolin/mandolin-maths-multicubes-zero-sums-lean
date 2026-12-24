import RR1296D4B2MasterFrozenGroup7
import RR1296D4B2QuarticProductSemantic
namespace RR1296D4B2MasterFrozenGroup7Check
open RR1296D4B2MasterFrozenGroup7 RR1296D4B2QuarticProductSemantic RR1296D4B2MasterRawSimple RR1296D4B2MasterRawSixEval Multicubes
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
lemma frozen_exact:∀r:Fin 8,∀j:Fin 66,raw r j=qRawLook true r j:=by decide +kernel
variable {K:Type*}[Field K][CharZero K]
lemma frozen_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Fin 8)(j:Fin 66):
 emb u i (raw r j)=rrFixedJet u i 7 r.val (masterMon j).1 (masterMon j).2:=by
 rw [frozen_exact,qRawLook_eval u i hu hi]
 rfl
#print axioms frozen_exact
#print axioms frozen_eval
end RR1296D4B2MasterFrozenGroup7Check



