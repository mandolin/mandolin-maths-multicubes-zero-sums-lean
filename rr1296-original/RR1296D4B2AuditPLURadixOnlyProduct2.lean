import RR1296D4B2AuditPLURadixOnlyData
namespace RR1296D4B2AuditPLURadixOnlyProduct2
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma aLimit20:∀j:Fin 6,AP 20 j<B^f:=by decide +kernel
lemma aBound20F:∀k:Fin f,∀j:Fin 6,leftN B (AP 20) k.val j≤100049:=by decide +kernel
lemma aBound20 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 20) k j≤100049:=aBound20F ⟨k,hk⟩ j
lemma check20:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨20,by decide⟩) c))=ipResidue (radixChannels B f (AP 20) (uP c.val)):=by decide +kernel
theorem actual_row20 (c:Fin n):cachedMatrix radixLabel (pF ⟨20,by decide⟩) c=tailExp PL PU 20 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 20 c.val _ hf (by decide) validB aLimit20 (uPLimit c) aBound20 (uPDigitBound c) (check20 c)
#print axioms actual_row20
lemma aLimit21:∀j:Fin 6,AP 21 j<B^f:=by decide +kernel
lemma aBound21F:∀k:Fin f,∀j:Fin 6,leftN B (AP 21) k.val j≤100049:=by decide +kernel
lemma aBound21 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 21) k j≤100049:=aBound21F ⟨k,hk⟩ j
lemma check21:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨21,by decide⟩) c))=ipResidue (radixChannels B f (AP 21) (uP c.val)):=by decide +kernel
theorem actual_row21 (c:Fin n):cachedMatrix radixLabel (pF ⟨21,by decide⟩) c=tailExp PL PU 21 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 21 c.val _ hf (by decide) validB aLimit21 (uPLimit c) aBound21 (uPDigitBound c) (check21 c)
#print axioms actual_row21
lemma aLimit22:∀j:Fin 6,AP 22 j<B^f:=by decide +kernel
lemma aBound22F:∀k:Fin f,∀j:Fin 6,leftN B (AP 22) k.val j≤100049:=by decide +kernel
lemma aBound22 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 22) k j≤100049:=aBound22F ⟨k,hk⟩ j
lemma check22:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨22,by decide⟩) c))=ipResidue (radixChannels B f (AP 22) (uP c.val)):=by decide +kernel
theorem actual_row22 (c:Fin n):cachedMatrix radixLabel (pF ⟨22,by decide⟩) c=tailExp PL PU 22 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 22 c.val _ hf (by decide) validB aLimit22 (uPLimit c) aBound22 (uPDigitBound c) (check22 c)
#print axioms actual_row22
lemma aLimit23:∀j:Fin 6,AP 23 j<B^f:=by decide +kernel
lemma aBound23F:∀k:Fin f,∀j:Fin 6,leftN B (AP 23) k.val j≤100049:=by decide +kernel
lemma aBound23 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 23) k j≤100049:=aBound23F ⟨k,hk⟩ j
lemma check23:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨23,by decide⟩) c))=ipResidue (radixChannels B f (AP 23) (uP c.val)):=by decide +kernel
theorem actual_row23 (c:Fin n):cachedMatrix radixLabel (pF ⟨23,by decide⟩) c=tailExp PL PU 23 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 23 c.val _ hf (by decide) validB aLimit23 (uPLimit c) aBound23 (uPDigitBound c) (check23 c)
#print axioms actual_row23
lemma aLimit24:∀j:Fin 6,AP 24 j<B^f:=by decide +kernel
lemma aBound24F:∀k:Fin f,∀j:Fin 6,leftN B (AP 24) k.val j≤100049:=by decide +kernel
lemma aBound24 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 24) k j≤100049:=aBound24F ⟨k,hk⟩ j
lemma check24:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨24,by decide⟩) c))=ipResidue (radixChannels B f (AP 24) (uP c.val)):=by decide +kernel
theorem actual_row24 (c:Fin n):cachedMatrix radixLabel (pF ⟨24,by decide⟩) c=tailExp PL PU 24 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 24 c.val _ hf (by decide) validB aLimit24 (uPLimit c) aBound24 (uPDigitBound c) (check24 c)
#print axioms actual_row24
lemma aLimit25:∀j:Fin 6,AP 25 j<B^f:=by decide +kernel
lemma aBound25F:∀k:Fin f,∀j:Fin 6,leftN B (AP 25) k.val j≤100049:=by decide +kernel
lemma aBound25 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 25) k j≤100049:=aBound25F ⟨k,hk⟩ j
lemma check25:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨25,by decide⟩) c))=ipResidue (radixChannels B f (AP 25) (uP c.val)):=by decide +kernel
theorem actual_row25 (c:Fin n):cachedMatrix radixLabel (pF ⟨25,by decide⟩) c=tailExp PL PU 25 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 25 c.val _ hf (by decide) validB aLimit25 (uPLimit c) aBound25 (uPDigitBound c) (check25 c)
#print axioms actual_row25
lemma aLimit26:∀j:Fin 6,AP 26 j<B^f:=by decide +kernel
lemma aBound26F:∀k:Fin f,∀j:Fin 6,leftN B (AP 26) k.val j≤100049:=by decide +kernel
lemma aBound26 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 26) k j≤100049:=aBound26F ⟨k,hk⟩ j
lemma check26:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨26,by decide⟩) c))=ipResidue (radixChannels B f (AP 26) (uP c.val)):=by decide +kernel
theorem actual_row26 (c:Fin n):cachedMatrix radixLabel (pF ⟨26,by decide⟩) c=tailExp PL PU 26 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 26 c.val _ hf (by decide) validB aLimit26 (uPLimit c) aBound26 (uPDigitBound c) (check26 c)
#print axioms actual_row26
lemma aLimit27:∀j:Fin 6,AP 27 j<B^f:=by decide +kernel
lemma aBound27F:∀k:Fin f,∀j:Fin 6,leftN B (AP 27) k.val j≤100049:=by decide +kernel
lemma aBound27 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 27) k j≤100049:=aBound27F ⟨k,hk⟩ j
lemma check27:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨27,by decide⟩) c))=ipResidue (radixChannels B f (AP 27) (uP c.val)):=by decide +kernel
theorem actual_row27 (c:Fin n):cachedMatrix radixLabel (pF ⟨27,by decide⟩) c=tailExp PL PU 27 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 27 c.val _ hf (by decide) validB aLimit27 (uPLimit c) aBound27 (uPDigitBound c) (check27 c)
#print axioms actual_row27
lemma aLimit28:∀j:Fin 6,AP 28 j<B^f:=by decide +kernel
lemma aBound28F:∀k:Fin f,∀j:Fin 6,leftN B (AP 28) k.val j≤100049:=by decide +kernel
lemma aBound28 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 28) k j≤100049:=aBound28F ⟨k,hk⟩ j
lemma check28:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨28,by decide⟩) c))=ipResidue (radixChannels B f (AP 28) (uP c.val)):=by decide +kernel
theorem actual_row28 (c:Fin n):cachedMatrix radixLabel (pF ⟨28,by decide⟩) c=tailExp PL PU 28 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 28 c.val _ hf (by decide) validB aLimit28 (uPLimit c) aBound28 (uPDigitBound c) (check28 c)
#print axioms actual_row28
lemma aLimit29:∀j:Fin 6,AP 29 j<B^f:=by decide +kernel
lemma aBound29F:∀k:Fin f,∀j:Fin 6,leftN B (AP 29) k.val j≤100049:=by decide +kernel
lemma aBound29 (k:Nat)(hk:k<f)(j:Fin 6):leftN B (AP 29) k j≤100049:=aBound29F ⟨k,hk⟩ j
lemma check29:∀c:Fin n,ipResidue (encode (cachedMatrix radixLabel (pF ⟨29,by decide⟩) c))=ipResidue (radixChannels B f (AP 29) (uP c.val)):=by decide +kernel
theorem actual_row29 (c:Fin n):cachedMatrix radixLabel (pF ⟨29,by decide⟩) c=tailExp PL PU 29 c.val 0 f:=
 packed_only_cell B f 100049 AP uP 29 c.val _ hf (by decide) validB aLimit29 (uPLimit c) aBound29 (uPDigitBound c) (check29 c)
#print axioms actual_row29
end RR1296D4B2AuditPLURadixOnlyProduct2
