import RR1296D4B2AuditLegacyPackedTransport
import RR1296D4B2AuditFinitePlanInterface
namespace RR1296D4B2AuditLegacyPlanTransport
open RR1296D4B2AuditLegacyPackedTransport RR1296D4B2AuditRadixUnpack RR1296D4B2AuditFinitePlanInterface RR1296D4B2AuditFourArithmetic
variable {f n:Nat}
theorem legacy_finite_plan (hf:0<f)(L U:Nat→Nat→Four)(J K:Nat→Nat)(O:Nat→Fin f→Fin f)
 (h:FinitePlanChecks hf L U J K O n):
 FinitePlanChecks hf (pLf (2^45) (legacyA L f)) (pUf (2^45) f (legacyC U f)) J K O n:=by
 rcases h with ⟨colB,colI,rowB,selectF,nextF,firstF,unitF,belowF,skipF⟩
 refine ⟨colB,colI,rowB,selectF,nextF,?_,?_,?_,?_⟩
 · intro t r ht hr
   rw [legacyL_eq L f (O t.val r).val t.val t.isLt]
   exact firstF t r ht hr
 · intro t
   rw [legacyU_eq U f (J t.val) t.val t.isLt]
   exact unitF t
 · intro t a hta
   rw [legacyU_eq U f (J t.val) a.val a.isLt]
   exact belowF t a hta
 · intro t c hcl hcu a ha
   rw [legacyU_eq U f c.val a.val a.isLt]
   exact skipF t c hcl hcu a ha
theorem legacy_finite_lower (L:Nat→Nat→Four)(h:FiniteLowerChecks L f):
 FiniteLowerChecks (pLf (2^45) (legacyA L f)) f:=by
 refine ⟨?_,?_⟩
 · intro r;rw [legacyL_eq L f r.val r.val r.isLt];exact h.1 r
 · intro r a hra;rw [legacyL_eq L f r.val a.val a.isLt];exact h.2 r a hra
#print axioms legacy_finite_plan
#print axioms legacy_finite_lower
end RR1296D4B2AuditLegacyPlanTransport
