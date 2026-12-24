import RR1296D4B2ActualStartDbankNeutral
import RR1296D4B2ActualDpFullNeutral
namespace RR1296D4B2ActualStartSupportRootRecovery
open D6FormalActualPorts AtlasD6UniversalStart AtlasD6ActualLowerBank
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_support_root_recovery (s:Start ℤ)(hB:dbank s one=one)(hDp:dpFull s one=one):
 ∀j:Fin 4,s.raw (supportRead j)*(sup s j one).num+s.raw (supportReadNext j)*s.q=1:=by
 intro j
 have H:=congrFun hDp (supportRead j)
 have Hs:dpFull s one (supportRead j)=allSupport s one (supportRead j):=by
  fin_cases j <;> simp [dpFull,dbank,lower,early,b137,b181,supportRead]
 rw [Hs] at H
 fin_cases j <;> simp [allSupport,hB,supportRead,supportReadNext] at H ⊢ <;> exact H
#print axioms actual_support_root_recovery
end RR1296D4B2ActualStartSupportRootRecovery
