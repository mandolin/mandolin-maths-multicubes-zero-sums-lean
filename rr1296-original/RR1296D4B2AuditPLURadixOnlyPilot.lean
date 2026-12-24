import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyPilot
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma r37:f≥38:=by decide
lemma r37lt:37<f:=by decide
lemma aLimit37:∀j:Fin 6,AP 37 j<B^f:=by decide +kernel
lemma aBound37F:∀k:Fin f,∀j:Fin 6,leftN B (AP 37) k.val j≤100049:=by decide +kernel
lemma aBound37 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 37) k j≤100049:=aBound37F ⟨k,hk⟩ j
lemma check37:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨37,r37lt⟩) c))=ipResidue (radixChannels B f (AP 37) (uP c.val)):=by decide +kernel
theorem actual_row37 (c:Fin n):cachedMatrix radixLabel (pF ⟨37,r37lt⟩) c=tailExp PL PU 37 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 37 c.val _ hf (by decide) validB aLimit37 (uPLimit c) aBound37 (uPDigitBound c) (check37 c)
#print axioms aLimit37
#print axioms aBound37F
#print axioms check37
#print axioms actual_row37
end RR1296D4B2AuditPLURadixOnlyPilot

