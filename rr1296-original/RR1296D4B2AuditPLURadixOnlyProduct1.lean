import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyProduct1
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma aLimit10:∀j:Fin 6,AP 10 j<B^f:=by decide +kernel
lemma aBound10F:∀k:Fin f,∀j:Fin 6,leftN B (AP 10) k.val j≤100049:=by decide +kernel
lemma aBound10 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 10) k j≤100049:=aBound10F ⟨k,hk⟩ j
lemma check10:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨10,by decide⟩) c))=ipResidue (radixChannels B f (AP 10) (uP c.val)):=by decide +kernel
theorem actual_row10 (c:Fin n):cachedMatrix radixLabel (pF ⟨10,by decide⟩) c=tailExp PL PU 10 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 10 c.val _ hf (by decide) validB aLimit10 (uPLimit c) aBound10 (uPDigitBound c) (check10 c)
#print axioms actual_row10
lemma aLimit11:∀j:Fin 6,AP 11 j<B^f:=by decide +kernel
lemma aBound11F:∀k:Fin f,∀j:Fin 6,leftN B (AP 11) k.val j≤100049:=by decide +kernel
lemma aBound11 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 11) k j≤100049:=aBound11F ⟨k,hk⟩ j
lemma check11:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨11,by decide⟩) c))=ipResidue (radixChannels B f (AP 11) (uP c.val)):=by decide +kernel
theorem actual_row11 (c:Fin n):cachedMatrix radixLabel (pF ⟨11,by decide⟩) c=tailExp PL PU 11 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 11 c.val _ hf (by decide) validB aLimit11 (uPLimit c) aBound11 (uPDigitBound c) (check11 c)
#print axioms actual_row11
lemma aLimit12:∀j:Fin 6,AP 12 j<B^f:=by decide +kernel
lemma aBound12F:∀k:Fin f,∀j:Fin 6,leftN B (AP 12) k.val j≤100049:=by decide +kernel
lemma aBound12 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 12) k j≤100049:=aBound12F ⟨k,hk⟩ j
lemma check12:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨12,by decide⟩) c))=ipResidue (radixChannels B f (AP 12) (uP c.val)):=by decide +kernel
theorem actual_row12 (c:Fin n):cachedMatrix radixLabel (pF ⟨12,by decide⟩) c=tailExp PL PU 12 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 12 c.val _ hf (by decide) validB aLimit12 (uPLimit c) aBound12 (uPDigitBound c) (check12 c)
#print axioms actual_row12
lemma aLimit13:∀j:Fin 6,AP 13 j<B^f:=by decide +kernel
lemma aBound13F:∀k:Fin f,∀j:Fin 6,leftN B (AP 13) k.val j≤100049:=by decide +kernel
lemma aBound13 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 13) k j≤100049:=aBound13F ⟨k,hk⟩ j
lemma check13:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨13,by decide⟩) c))=ipResidue (radixChannels B f (AP 13) (uP c.val)):=by decide +kernel
theorem actual_row13 (c:Fin n):cachedMatrix radixLabel (pF ⟨13,by decide⟩) c=tailExp PL PU 13 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 13 c.val _ hf (by decide) validB aLimit13 (uPLimit c) aBound13 (uPDigitBound c) (check13 c)
#print axioms actual_row13
lemma aLimit14:∀j:Fin 6,AP 14 j<B^f:=by decide +kernel
lemma aBound14F:∀k:Fin f,∀j:Fin 6,leftN B (AP 14) k.val j≤100049:=by decide +kernel
lemma aBound14 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 14) k j≤100049:=aBound14F ⟨k,hk⟩ j
lemma check14:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨14,by decide⟩) c))=ipResidue (radixChannels B f (AP 14) (uP c.val)):=by decide +kernel
theorem actual_row14 (c:Fin n):cachedMatrix radixLabel (pF ⟨14,by decide⟩) c=tailExp PL PU 14 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 14 c.val _ hf (by decide) validB aLimit14 (uPLimit c) aBound14 (uPDigitBound c) (check14 c)
#print axioms actual_row14
lemma aLimit15:∀j:Fin 6,AP 15 j<B^f:=by decide +kernel
lemma aBound15F:∀k:Fin f,∀j:Fin 6,leftN B (AP 15) k.val j≤100049:=by decide +kernel
lemma aBound15 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 15) k j≤100049:=aBound15F ⟨k,hk⟩ j
lemma check15:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨15,by decide⟩) c))=ipResidue (radixChannels B f (AP 15) (uP c.val)):=by decide +kernel
theorem actual_row15 (c:Fin n):cachedMatrix radixLabel (pF ⟨15,by decide⟩) c=tailExp PL PU 15 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 15 c.val _ hf (by decide) validB aLimit15 (uPLimit c) aBound15 (uPDigitBound c) (check15 c)
#print axioms actual_row15
lemma aLimit16:∀j:Fin 6,AP 16 j<B^f:=by decide +kernel
lemma aBound16F:∀k:Fin f,∀j:Fin 6,leftN B (AP 16) k.val j≤100049:=by decide +kernel
lemma aBound16 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 16) k j≤100049:=aBound16F ⟨k,hk⟩ j
lemma check16:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨16,by decide⟩) c))=ipResidue (radixChannels B f (AP 16) (uP c.val)):=by decide +kernel
theorem actual_row16 (c:Fin n):cachedMatrix radixLabel (pF ⟨16,by decide⟩) c=tailExp PL PU 16 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 16 c.val _ hf (by decide) validB aLimit16 (uPLimit c) aBound16 (uPDigitBound c) (check16 c)
#print axioms actual_row16
lemma aLimit17:∀j:Fin 6,AP 17 j<B^f:=by decide +kernel
lemma aBound17F:∀k:Fin f,∀j:Fin 6,leftN B (AP 17) k.val j≤100049:=by decide +kernel
lemma aBound17 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 17) k j≤100049:=aBound17F ⟨k,hk⟩ j
lemma check17:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨17,by decide⟩) c))=ipResidue (radixChannels B f (AP 17) (uP c.val)):=by decide +kernel
theorem actual_row17 (c:Fin n):cachedMatrix radixLabel (pF ⟨17,by decide⟩) c=tailExp PL PU 17 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 17 c.val _ hf (by decide) validB aLimit17 (uPLimit c) aBound17 (uPDigitBound c) (check17 c)
#print axioms actual_row17
lemma aLimit18:∀j:Fin 6,AP 18 j<B^f:=by decide +kernel
lemma aBound18F:∀k:Fin f,∀j:Fin 6,leftN B (AP 18) k.val j≤100049:=by decide +kernel
lemma aBound18 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 18) k j≤100049:=aBound18F ⟨k,hk⟩ j
lemma check18:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨18,by decide⟩) c))=ipResidue (radixChannels B f (AP 18) (uP c.val)):=by decide +kernel
theorem actual_row18 (c:Fin n):cachedMatrix radixLabel (pF ⟨18,by decide⟩) c=tailExp PL PU 18 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 18 c.val _ hf (by decide) validB aLimit18 (uPLimit c) aBound18 (uPDigitBound c) (check18 c)
#print axioms actual_row18
lemma aLimit19:∀j:Fin 6,AP 19 j<B^f:=by decide +kernel
lemma aBound19F:∀k:Fin f,∀j:Fin 6,leftN B (AP 19) k.val j≤100049:=by decide +kernel
lemma aBound19 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 19) k j≤100049:=aBound19F ⟨k,hk⟩ j
lemma check19:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨19,by decide⟩) c))=ipResidue (radixChannels B f (AP 19) (uP c.val)):=by decide +kernel
theorem actual_row19 (c:Fin n):cachedMatrix radixLabel (pF ⟨19,by decide⟩) c=tailExp PL PU 19 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 19 c.val _ hf (by decide) validB aLimit19 (uPLimit c) aBound19 (uPDigitBound c) (check19 c)
#print axioms actual_row19
end RR1296D4B2AuditPLURadixOnlyProduct1
