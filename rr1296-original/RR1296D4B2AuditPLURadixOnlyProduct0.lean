import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyProduct0
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma aLimit0:∀j:Fin 6,AP 0 j<B^f:=by decide +kernel
lemma aBound0F:∀k:Fin f,∀j:Fin 6,leftN B (AP 0) k.val j≤100049:=by decide +kernel
lemma aBound0 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 0) k j≤100049:=aBound0F ⟨k,hk⟩ j
lemma check0:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨0,by decide⟩) c))=ipResidue (radixChannels B f (AP 0) (uP c.val)):=by decide +kernel
theorem actual_row0 (c:Fin n):cachedMatrix radixLabel (pF ⟨0,by decide⟩) c=tailExp PL PU 0 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 0 c.val _ hf (by decide) validB aLimit0 (uPLimit c) aBound0 (uPDigitBound c) (check0 c)
#print axioms actual_row0
lemma aLimit1:∀j:Fin 6,AP 1 j<B^f:=by decide +kernel
lemma aBound1F:∀k:Fin f,∀j:Fin 6,leftN B (AP 1) k.val j≤100049:=by decide +kernel
lemma aBound1 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 1) k j≤100049:=aBound1F ⟨k,hk⟩ j
lemma check1:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨1,by decide⟩) c))=ipResidue (radixChannels B f (AP 1) (uP c.val)):=by decide +kernel
theorem actual_row1 (c:Fin n):cachedMatrix radixLabel (pF ⟨1,by decide⟩) c=tailExp PL PU 1 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 1 c.val _ hf (by decide) validB aLimit1 (uPLimit c) aBound1 (uPDigitBound c) (check1 c)
#print axioms actual_row1
lemma aLimit2:∀j:Fin 6,AP 2 j<B^f:=by decide +kernel
lemma aBound2F:∀k:Fin f,∀j:Fin 6,leftN B (AP 2) k.val j≤100049:=by decide +kernel
lemma aBound2 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 2) k j≤100049:=aBound2F ⟨k,hk⟩ j
lemma check2:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨2,by decide⟩) c))=ipResidue (radixChannels B f (AP 2) (uP c.val)):=by decide +kernel
theorem actual_row2 (c:Fin n):cachedMatrix radixLabel (pF ⟨2,by decide⟩) c=tailExp PL PU 2 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 2 c.val _ hf (by decide) validB aLimit2 (uPLimit c) aBound2 (uPDigitBound c) (check2 c)
#print axioms actual_row2
lemma aLimit3:∀j:Fin 6,AP 3 j<B^f:=by decide +kernel
lemma aBound3F:∀k:Fin f,∀j:Fin 6,leftN B (AP 3) k.val j≤100049:=by decide +kernel
lemma aBound3 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 3) k j≤100049:=aBound3F ⟨k,hk⟩ j
lemma check3:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨3,by decide⟩) c))=ipResidue (radixChannels B f (AP 3) (uP c.val)):=by decide +kernel
theorem actual_row3 (c:Fin n):cachedMatrix radixLabel (pF ⟨3,by decide⟩) c=tailExp PL PU 3 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 3 c.val _ hf (by decide) validB aLimit3 (uPLimit c) aBound3 (uPDigitBound c) (check3 c)
#print axioms actual_row3
lemma aLimit4:∀j:Fin 6,AP 4 j<B^f:=by decide +kernel
lemma aBound4F:∀k:Fin f,∀j:Fin 6,leftN B (AP 4) k.val j≤100049:=by decide +kernel
lemma aBound4 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 4) k j≤100049:=aBound4F ⟨k,hk⟩ j
lemma check4:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨4,by decide⟩) c))=ipResidue (radixChannels B f (AP 4) (uP c.val)):=by decide +kernel
theorem actual_row4 (c:Fin n):cachedMatrix radixLabel (pF ⟨4,by decide⟩) c=tailExp PL PU 4 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 4 c.val _ hf (by decide) validB aLimit4 (uPLimit c) aBound4 (uPDigitBound c) (check4 c)
#print axioms actual_row4
lemma aLimit5:∀j:Fin 6,AP 5 j<B^f:=by decide +kernel
lemma aBound5F:∀k:Fin f,∀j:Fin 6,leftN B (AP 5) k.val j≤100049:=by decide +kernel
lemma aBound5 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 5) k j≤100049:=aBound5F ⟨k,hk⟩ j
lemma check5:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨5,by decide⟩) c))=ipResidue (radixChannels B f (AP 5) (uP c.val)):=by decide +kernel
theorem actual_row5 (c:Fin n):cachedMatrix radixLabel (pF ⟨5,by decide⟩) c=tailExp PL PU 5 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 5 c.val _ hf (by decide) validB aLimit5 (uPLimit c) aBound5 (uPDigitBound c) (check5 c)
#print axioms actual_row5
lemma aLimit6:∀j:Fin 6,AP 6 j<B^f:=by decide +kernel
lemma aBound6F:∀k:Fin f,∀j:Fin 6,leftN B (AP 6) k.val j≤100049:=by decide +kernel
lemma aBound6 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 6) k j≤100049:=aBound6F ⟨k,hk⟩ j
lemma check6:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨6,by decide⟩) c))=ipResidue (radixChannels B f (AP 6) (uP c.val)):=by decide +kernel
theorem actual_row6 (c:Fin n):cachedMatrix radixLabel (pF ⟨6,by decide⟩) c=tailExp PL PU 6 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 6 c.val _ hf (by decide) validB aLimit6 (uPLimit c) aBound6 (uPDigitBound c) (check6 c)
#print axioms actual_row6
lemma aLimit7:∀j:Fin 6,AP 7 j<B^f:=by decide +kernel
lemma aBound7F:∀k:Fin f,∀j:Fin 6,leftN B (AP 7) k.val j≤100049:=by decide +kernel
lemma aBound7 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 7) k j≤100049:=aBound7F ⟨k,hk⟩ j
lemma check7:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨7,by decide⟩) c))=ipResidue (radixChannels B f (AP 7) (uP c.val)):=by decide +kernel
theorem actual_row7 (c:Fin n):cachedMatrix radixLabel (pF ⟨7,by decide⟩) c=tailExp PL PU 7 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 7 c.val _ hf (by decide) validB aLimit7 (uPLimit c) aBound7 (uPDigitBound c) (check7 c)
#print axioms actual_row7
lemma aLimit8:∀j:Fin 6,AP 8 j<B^f:=by decide +kernel
lemma aBound8F:∀k:Fin f,∀j:Fin 6,leftN B (AP 8) k.val j≤100049:=by decide +kernel
lemma aBound8 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 8) k j≤100049:=aBound8F ⟨k,hk⟩ j
lemma check8:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨8,by decide⟩) c))=ipResidue (radixChannels B f (AP 8) (uP c.val)):=by decide +kernel
theorem actual_row8 (c:Fin n):cachedMatrix radixLabel (pF ⟨8,by decide⟩) c=tailExp PL PU 8 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 8 c.val _ hf (by decide) validB aLimit8 (uPLimit c) aBound8 (uPDigitBound c) (check8 c)
#print axioms actual_row8
lemma aLimit9:∀j:Fin 6,AP 9 j<B^f:=by decide +kernel
lemma aBound9F:∀k:Fin f,∀j:Fin 6,leftN B (AP 9) k.val j≤100049:=by decide +kernel
lemma aBound9 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 9) k j≤100049:=aBound9F ⟨k,hk⟩ j
lemma check9:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨9,by decide⟩) c))=ipResidue (radixChannels B f (AP 9) (uP c.val)):=by decide +kernel
theorem actual_row9 (c:Fin n):cachedMatrix radixLabel (pF ⟨9,by decide⟩) c=tailExp PL PU 9 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 9 c.val _ hf (by decide) validB aLimit9 (uPLimit c) aBound9 (uPDigitBound c) (check9 c)
#print axioms actual_row9
end RR1296D4B2AuditPLURadixOnlyProduct0
