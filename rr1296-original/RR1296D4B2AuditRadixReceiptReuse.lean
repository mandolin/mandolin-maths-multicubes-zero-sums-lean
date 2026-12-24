import RR1296D4B2AuditUnifiedPackedReceipt
import RR1296D4B2AuditPLURadixOnlyFinal
namespace RR1296D4B2AuditRadixReceiptReuse
open RR1296D4B2AuditUnifiedPackedReceipt RR1296D4B2AuditPackedLabelInterface RR1296D4B2AuditFinitePlanInterface RR1296D4B2AuditPLURadixData RR1296D4B2AuditPLURadixPackedData RR1296D4B2AuditPLURadixOnlyData RR1296D4B2AuditPLURadixOnlyShape RR1296D4B2AuditPLURadixSplit RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixPilot RR1296D4B2AuditPLURadixRow RR1296D4B2AuditPLURadixOnlyOldRow RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def d:PackedLabelData radixLabel:=⟨AP,uP,pF,oF,Jn,Kn,pc,ic,fun j=>keep[j.val]!⟩
lemma width:f+24=n:=by decide
lemma lLimit38 (j:Fin 6):AP rowN j<B^f:=by
 unfold AP;rw [if_pos rfl,lPack]
 apply pack_lt
 intro k hk;exact lt_of_le_of_lt (lBounds k hk j) (by decide)
lemma lBound38 (k:Fin f)(j:Fin 6):leftN B (AP rowN) k.val j≤100049:=by
 rw [oldLDigit k.val k.isLt j];exact lBoundsF k j
lemma check38 (c:Fin n):
 ipResidue (encode (cachedMatrix radixLabel (pF ⟨rowN,rBound⟩) c))=ipResidue (radixChannels B f (AP rowN) (uP c.val)):=by
 have E:AP rowN=lP:=by funext j;simp [AP]
 rw [E]
 by_cases h:c.val<62
 · exact check62 ⟨c.val,h⟩
 · have e:c=⟨colN,cBound⟩:=by apply Fin.ext;have H:=n_val;have h1:=c.isLt;change c.val=n-1;omega
   rw[e];exact check_one
lemma packed_a_limit (r:Fin f)(j:Fin 6):AP r.val j<B^f:=by
 fin_cases r
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit0 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit1 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit2 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit3 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit4 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit5 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit6 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit7 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit8 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aLimit9 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit10 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit11 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit12 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit13 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit14 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit15 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit16 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit17 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit18 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aLimit19 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit20 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit21 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit22 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit23 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit24 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit25 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit26 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit27 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit28 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aLimit29 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit30 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit31 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit32 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit33 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit34 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit35 j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aLimit36 j
 · exact RR1296D4B2AuditPLURadixOnlyPilot.aLimit37 j
 · exact lLimit38 j
lemma packed_a_bound (r k:Fin f)(j:Fin 6):leftN B (AP r.val) k.val j≤100049:=by
 fin_cases r
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound0F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound1F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound2F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound3F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound4F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound5F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound6F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound7F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound8F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.aBound9F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound10F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound11F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound12F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound13F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound14F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound15F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound16F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound17F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound18F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.aBound19F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound20F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound21F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound22F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound23F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound24F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound25F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound26F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound27F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound28F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.aBound29F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound30F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound31F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound32F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound33F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound34F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound35F k j
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.aBound36F k j
 · exact RR1296D4B2AuditPLURadixOnlyPilot.aBound37F k j
 · exact lBound38 k j
lemma packed_check (r:Fin f)(c:Fin n):ipResidue (encode (cachedMatrix radixLabel (pF r) c))=ipResidue (radixChannels B f (AP r.val) (uP c.val)):=by
 fin_cases r
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check0 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check1 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check2 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check3 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check4 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check5 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check6 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check7 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check8 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct0.check9 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check10 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check11 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check12 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check13 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check14 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check15 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check16 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check17 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check18 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct1.check19 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check20 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check21 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check22 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check23 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check24 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check25 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check26 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check27 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check28 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct2.check29 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check30 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check31 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check32 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check33 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check34 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check35 c
 · exact RR1296D4B2AuditPLURadixOnlyProduct3.check36 c
 · exact RR1296D4B2AuditPLURadixOnlyPilot.check37 c
 · exact check38 c
lemma packed_checks:PackedChecks radixLabel B 100049 AP uP pF:=
 ⟨packed_a_limit,uPLimit,packed_a_bound,(fun c k j=>uPDigitBound c k.val k.isLt j),packed_check⟩
lemma plan_checks:FinitePlanChecks hf PL PU Jn Kn oF n:=
 ⟨colB,colI,rowB,selectF,nextF,firstF,unitF,belowF,skipF⟩
lemma lower_checks:FiniteLowerChecks PL f:=⟨diagF,lowF⟩
lemma sortedKeep:∀a c:Fin 24,a.val<c.val→keep[a.val]!<keep[c.val]!:=by decide +kernel
theorem actual_receipt:FullChecks radixLabel B 100049 hf hn width d:=by
 refine ⟨p_left,p_right,plan_checks,lower_checks,packed_checks,il,ir,?_,?_,sortedKeep⟩
 · intro k;exact split_left k
 · intro k;exact split_right k
#print axioms packed_checks
#print axioms plan_checks
def actual_unified_T {K:Type*}[Field K][CharZero K](u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K):=
 unified_packed_T u i hu hi x y radixLabel B 100049 hf hn width d (by decide) validB actual_receipt
#print axioms actual_unified_T
#print axioms actual_receipt
end RR1296D4B2AuditRadixReceiptReuse


