import RR1296D4B2MasterFrozenGroup8
import RR1296D4B2MasterRawSimple
namespace RR1296D4B2MasterFrozenGroup8Check
open RR1296D4B2MasterFrozenGroup8 RR1296D4B2MasterRawSimple RR1296D4B2MasterRawSixEval Multicubes
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
lemma frozen_exact:∀r:Fin 2,∀j:Fin 66,raw r j=rawSimple 8 r.val (masterMon j).1 (masterMon j).2:=by decide +kernel
variable {K:Type*}[Field K][CharZero K]
lemma frozen_eval (u i:K)(hu:u^3=2)(hi:i^2= -1)(r:Fin 2)(j:Fin 66):
 emb u i (raw r j)=rrFixedJet u i 8 r.val (masterMon j).1 (masterMon j).2:=by
 rw [frozen_exact,rawSimple_eval u i hu hi]
 rfl
#print axioms frozen_exact
#print axioms frozen_eval
end RR1296D4B2MasterFrozenGroup8Check
