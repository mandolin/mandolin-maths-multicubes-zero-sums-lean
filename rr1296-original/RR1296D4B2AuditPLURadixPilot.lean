import RR1296D4B2AuditPLURadixPackedData
namespace RR1296D4B2AuditPLURadixPilot
open RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditRadixFour RR1296D4B2AuditRadixDot RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditPLUTail
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
lemma lBoundsF:∀k:Fin f,∀ j:Fin 6,lN k.val j≤100049:=by decide +kernel
lemma lPackF:∀j:Fin 6,lP j=fastPack B (fun k=>lN k j) 0 f:=by decide +kernel
lemma lBounds (k:Nat)(hk:k<f)(j:Fin 6):lN k j≤100049:=lBoundsF ⟨k,hk⟩ j
lemma lPack (j:Fin 6):lP j=pack B f (fun k=>lN k j):=by rw [lPackF,fastPack_eq];simp
def colN:Nat:=n-1
lemma cBound:colN<n:=by decide +kernel
lemma rBound:rowN<f:=by decide +kernel
lemma uBoundsF:∀k:Fin f,∀ j:Fin 6,uN colN k.val j≤100049:=by decide +kernel
lemma uPackF:∀j:Fin 6,uP colN j=fastPack B (fun k=>uN colN (f-1-k) j) 0 f:=by decide +kernel
lemma uBounds (k:Nat)(hk:k<f)(j:Fin 6):uN colN k j≤100049:=uBoundsF ⟨k,hk⟩ j
lemma uPack (j:Fin 6):uP colN j=pack B f (fun k=>uN colN (f-1-k) j):=by rw [uPackF,fastPack_eq];simp
lemma radix_eq_tail:radixChannels B f lP (uP colN)=ipTail Li Ui rowN colN 0 f:=by
 rw [ipTail_channels]
 exact radixChannels_eq B f 100049 lN (uN colN) hf validB lBounds uBounds lP (uP colN) lPack uPack
lemma check_one:
 ipResidue (encode (cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨colN,cBound⟩))=ipResidue (radixChannels B f lP (uP colN)):=by decide +kernel
theorem actual_cell:
 cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨colN,cBound⟩=tailExp Lf Uf rowN colN 0 f:=by
 have H:=checked_ipTail Li Ui rowN colN 0 f (encode (cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) ⟨colN,cBound⟩)) (by rw [←radix_eq_tail];exact check_one)
 simpa only [decode_encode,decode_Li,decode_Ui] using H
#print axioms lPackF
#print axioms uPackF
#print axioms radix_eq_tail
#print axioms actual_cell
end RR1296D4B2AuditPLURadixPilot
