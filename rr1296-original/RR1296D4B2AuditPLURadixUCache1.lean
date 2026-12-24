import RR1296D4B2AuditPLURadixPackedData
namespace RR1296D4B2AuditPLURadixUCache1
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditRadixDot
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
lemma uBoundsF:∀c:Fin 16,∀k:Fin f,∀j:Fin 6,uN (16+c.val) k.val j≤100049:=by decide +kernel
lemma uPackF:∀c:Fin 16,∀j:Fin 6,uP (16+c.val) j=fastPack B (fun k=>uN (16+c.val) (f-1-k) j) 0 f:=by decide +kernel
#print axioms uBoundsF
#print axioms uPackF
end RR1296D4B2AuditPLURadixUCache1
