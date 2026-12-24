import RR1296D4B2AuditPLURadixUCache0
import RR1296D4B2AuditPLURadixUCache1
import RR1296D4B2AuditPLURadixUCache2
import RR1296D4B2AuditPLURadixUCache3
import RR1296D4B2AuditPLURadixPilot
namespace RR1296D4B2AuditPLURadixRow
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixPilot RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
lemma uBoundsAll (c:Fin 62)(k:Fin f)(j:Fin 6):uN c.val k.val j≤100049:=by
 fin_cases c
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨0,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨1,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨2,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨3,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨4,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨5,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨6,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨7,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨8,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨9,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨10,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨11,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨12,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨13,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨14,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache0.uBoundsF ⟨15,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨0,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨1,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨2,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨3,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨4,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨5,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨6,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨7,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨8,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨9,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨10,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨11,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨12,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨13,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨14,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache1.uBoundsF ⟨15,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨0,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨1,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨2,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨3,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨4,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨5,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨6,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨7,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨8,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨9,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨10,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨11,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨12,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨13,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨14,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache2.uBoundsF ⟨15,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨0,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨1,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨2,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨3,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨4,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨5,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨6,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨7,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨8,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨9,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨10,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨11,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨12,by decide⟩ k j
 · exact RR1296D4B2AuditPLURadixUCache3.uBoundsF ⟨13,by decide⟩ k j
lemma uPackAll (c:Fin 62)(j:Fin 6):uP c.val j=fastPack B (fun k=>uN c.val (f-1-k) j) 0 f:=by
 fin_cases c
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨0,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨1,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨2,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨3,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨4,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨5,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨6,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨7,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨8,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨9,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨10,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨11,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨12,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨13,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨14,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache0.uPackF ⟨15,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨0,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨1,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨2,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨3,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨4,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨5,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨6,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨7,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨8,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨9,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨10,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨11,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨12,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨13,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨14,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache1.uPackF ⟨15,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨0,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨1,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨2,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨3,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨4,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨5,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨6,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨7,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨8,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨9,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨10,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨11,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨12,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨13,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨14,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache2.uPackF ⟨15,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨0,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨1,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨2,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨3,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨4,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨5,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨6,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨7,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨8,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨9,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨10,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨11,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨12,by decide⟩ j
 · exact RR1296D4B2AuditPLURadixUCache3.uPackF ⟨13,by decide⟩ j
lemma cBound62 (c:Fin 62):c.val<n:=by have H:=n_val;have h:=c.isLt;omega
lemma uBounds62 (c:Fin 62)(k:Nat)(hk:k<f)(j:Fin 6):uN c.val k j≤100049:=uBoundsAll c ⟨k,hk⟩ j
lemma uPack62 (c:Fin 62)(j:Fin 6):uP c.val j=pack B f (fun k=>uN c.val (f-1-k) j):=by rw [uPackAll,fastPack_eq];simp
lemma radix_eq_tail62 (c:Fin 62):radixChannels B f lP (uP c.val)=ipTail Li Ui rowN c.val 0 f:=by
 rw [ipTail_channels]
 exact radixChannels_eq B f 100049 lN (uN c.val) hf validB lBounds (uBounds62 c) lP (uP c.val) lPack (uPack62 c)
lemma check62:∀c:Fin 62,ipResidue (encode (cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨c.val,cBound62 c⟩))=ipResidue (radixChannels B f lP (uP c.val)):=by decide +kernel
lemma actual62 (c:Fin 62):cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨c.val,cBound62 c⟩=tailExp Lf Uf rowN c.val 0 f:=by
 have H:=checked_ipTail Li Ui rowN c.val 0 f (encode (cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨c.val,cBound62 c⟩)) (by rw [←radix_eq_tail62];exact check62 c)
 simpa only [decode_encode,decode_Li,decode_Ui] using H
theorem actual_row (c:Fin n):cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) c=tailExp Lf Uf rowN c.val 0 f:=by
 by_cases h:c.val<62
 · exact actual62 ⟨c.val,h⟩
 · have e:c=⟨colN,cBound⟩:=by apply Fin.ext;have H:=n_val;have h1:=c.isLt;change c.val=n-1;omega
   rw [e]
   exact actual_cell
#print axioms uBoundsAll
#print axioms uPackAll
#print axioms check62
#print axioms actual_row
end RR1296D4B2AuditPLURadixRow

