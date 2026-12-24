import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyProduct3
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma aLimit30:∀j:Fin 6,AP 30 j<B^f:=by decide +kernel
lemma aBound30F:∀k:Fin f,∀j:Fin 6,leftN B (AP 30) k.val j≤100049:=by decide +kernel
lemma aBound30 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 30) k j≤100049:=aBound30F ⟨k,hk⟩ j
lemma check30:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨30,by decide⟩) c))=ipResidue (radixChannels B f (AP 30) (uP c.val)):=by decide +kernel
theorem actual_row30 (c:Fin n):cachedMatrix radixLabel (pF ⟨30,by decide⟩) c=tailExp PL PU 30 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 30 c.val _ hf (by decide) validB aLimit30 (uPLimit c) aBound30 (uPDigitBound c) (check30 c)
#print axioms actual_row30
lemma aLimit31:∀j:Fin 6,AP 31 j<B^f:=by decide +kernel
lemma aBound31F:∀k:Fin f,∀j:Fin 6,leftN B (AP 31) k.val j≤100049:=by decide +kernel
lemma aBound31 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 31) k j≤100049:=aBound31F ⟨k,hk⟩ j
lemma check31:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨31,by decide⟩) c))=ipResidue (radixChannels B f (AP 31) (uP c.val)):=by decide +kernel
theorem actual_row31 (c:Fin n):cachedMatrix radixLabel (pF ⟨31,by decide⟩) c=tailExp PL PU 31 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 31 c.val _ hf (by decide) validB aLimit31 (uPLimit c) aBound31 (uPDigitBound c) (check31 c)
#print axioms actual_row31
lemma aLimit32:∀j:Fin 6,AP 32 j<B^f:=by decide +kernel
lemma aBound32F:∀k:Fin f,∀j:Fin 6,leftN B (AP 32) k.val j≤100049:=by decide +kernel
lemma aBound32 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 32) k j≤100049:=aBound32F ⟨k,hk⟩ j
lemma check32:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨32,by decide⟩) c))=ipResidue (radixChannels B f (AP 32) (uP c.val)):=by decide +kernel
theorem actual_row32 (c:Fin n):cachedMatrix radixLabel (pF ⟨32,by decide⟩) c=tailExp PL PU 32 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 32 c.val _ hf (by decide) validB aLimit32 (uPLimit c) aBound32 (uPDigitBound c) (check32 c)
#print axioms actual_row32
lemma aLimit33:∀j:Fin 6,AP 33 j<B^f:=by decide +kernel
lemma aBound33F:∀k:Fin f,∀j:Fin 6,leftN B (AP 33) k.val j≤100049:=by decide +kernel
lemma aBound33 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 33) k j≤100049:=aBound33F ⟨k,hk⟩ j
lemma check33:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨33,by decide⟩) c))=ipResidue (radixChannels B f (AP 33) (uP c.val)):=by decide +kernel
theorem actual_row33 (c:Fin n):cachedMatrix radixLabel (pF ⟨33,by decide⟩) c=tailExp PL PU 33 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 33 c.val _ hf (by decide) validB aLimit33 (uPLimit c) aBound33 (uPDigitBound c) (check33 c)
#print axioms actual_row33
lemma aLimit34:∀j:Fin 6,AP 34 j<B^f:=by decide +kernel
lemma aBound34F:∀k:Fin f,∀j:Fin 6,leftN B (AP 34) k.val j≤100049:=by decide +kernel
lemma aBound34 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 34) k j≤100049:=aBound34F ⟨k,hk⟩ j
lemma check34:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨34,by decide⟩) c))=ipResidue (radixChannels B f (AP 34) (uP c.val)):=by decide +kernel
theorem actual_row34 (c:Fin n):cachedMatrix radixLabel (pF ⟨34,by decide⟩) c=tailExp PL PU 34 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 34 c.val _ hf (by decide) validB aLimit34 (uPLimit c) aBound34 (uPDigitBound c) (check34 c)
#print axioms actual_row34
lemma aLimit35:∀j:Fin 6,AP 35 j<B^f:=by decide +kernel
lemma aBound35F:∀k:Fin f,∀j:Fin 6,leftN B (AP 35) k.val j≤100049:=by decide +kernel
lemma aBound35 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 35) k j≤100049:=aBound35F ⟨k,hk⟩ j
lemma check35:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨35,by decide⟩) c))=ipResidue (radixChannels B f (AP 35) (uP c.val)):=by decide +kernel
theorem actual_row35 (c:Fin n):cachedMatrix radixLabel (pF ⟨35,by decide⟩) c=tailExp PL PU 35 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 35 c.val _ hf (by decide) validB aLimit35 (uPLimit c) aBound35 (uPDigitBound c) (check35 c)
#print axioms actual_row35
lemma aLimit36:∀j:Fin 6,AP 36 j<B^f:=by decide +kernel
lemma aBound36F:∀k:Fin f,∀j:Fin 6,leftN B (AP 36) k.val j≤100049:=by decide +kernel
lemma aBound36 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 36) k j≤100049:=aBound36F ⟨k,hk⟩ j
lemma check36:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨36,by decide⟩) c))=ipResidue (radixChannels B f (AP 36) (uP c.val)):=by decide +kernel
theorem actual_row36 (c:Fin n):cachedMatrix radixLabel (pF ⟨36,by decide⟩) c=tailExp PL PU 36 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 36 c.val _ hf (by decide) validB aLimit36 (uPLimit c) aBound36 (uPDigitBound c) (check36 c)
#print axioms actual_row36
end RR1296D4B2AuditPLURadixOnlyProduct3
