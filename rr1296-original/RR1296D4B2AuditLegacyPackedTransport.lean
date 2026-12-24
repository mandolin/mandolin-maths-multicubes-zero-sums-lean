import RR1296D4B2AuditPackedLabelInterface
import RR1296D4B2AuditLabelRankBoundary
import RR1296D4B2AuditPLURadixCachedU
import RR1296D4B2AuditPLURadixOnlyOldRow
namespace RR1296D4B2AuditLegacyPackedTransport
open Multicubes RR1296D4B2AuditFourArithmetic RR1296D4B2MasterModSample RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditRadixDot RR1296D4B2AuditRadixFour RR1296D4B2AuditRadixUnpack RR1296D4B2AuditPackedLabelInterface RR1296D4B2AuditLabelRankBoundary RR1296D4B2AuditPLURadixCachedU RR1296D4B2AuditPLURadixOnlyOldRow RR1296D4B2AuditPLUTail RR1296D4B2AuditMasterCache RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
def natCoord (x:Four):Fin 6→Nat:=![x.plus.val,x.minus.val,x.qp.1.val,x.qp.2.val,x.qm.1.val,x.qm.2.val]
lemma coord_bound (x:Four)(j:Fin 6):natCoord x j<100049:=by
 fin_cases j
 · exact ZMod.val_lt x.plus
 · exact ZMod.val_lt x.minus
 · exact ZMod.val_lt x.qp.1
 · exact ZMod.val_lt x.qp.2
 · exact ZMod.val_lt x.qm.1
 · exact ZMod.val_lt x.qm.2
lemma natIP_natCoord (x:Four):natIP (natCoord x)=encode x:=by cases x <;> rfl
lemma decode_natCoord (x:Four):decode (natIP (natCoord x))=x:=by rw [natIP_natCoord,decode_encode]
lemma residue_eq_of_decode (a b:IPack)(h:decode a=decode b):ipResidue a=ipResidue b:=by
 have hp:(a.p:Sample)=(b.p:Sample):=congrArg Four.plus h
 have hm:(a.m:Sample)=(b.m:Sample):=congrArg Four.minus h
 have hx:(a.x:Sample)=(b.x:Sample):=congrArg (fun v:Four=>v.qp.1) h
 have hy:(a.y:Sample)=(b.y:Sample):=congrArg (fun v:Four=>v.qp.2) h
 have hz:(a.z:Sample)=(b.z:Sample):=congrArg (fun v:Four=>v.qm.1) h
 have hw:(a.w:Sample)=(b.w:Sample):=congrArg (fun v:Four=>v.qm.2) h
 have ep : a.p%(100049:Int)=b.p%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.p b.p 100049).1 hp
 have em : a.m%(100049:Int)=b.m%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.m b.m 100049).1 hm
 have ex : a.x%(100049:Int)=b.x%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.x b.x 100049).1 hx
 have ey : a.y%(100049:Int)=b.y%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.y b.y 100049).1 hy
 have ez : a.z%(100049:Int)=b.z%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.z b.z 100049).1 hz
 have ew : a.w%(100049:Int)=b.w%(100049:Int):=(ZMod.intCast_eq_intCast_iff' a.w b.w 100049).1 hw
 unfold ipResidue
 rw [ep,em,ex,ey,ez,ew]
def legacyA (L:Nat→Nat→Four)(f r:Nat)(j:Fin 6):Nat:=pack (2^45) f (fun k=>natCoord (L r k) j)
def legacyC (U:Nat→Nat→Four)(f c:Nat)(j:Fin 6):Nat:=pack (2^45) f (fun k=>natCoord (U (f-1-k) c) j)
lemma legacyA_lt (L:Nat→Nat→Four)(f r:Nat)(j:Fin 6):legacyA L f r j<(2^45)^f:=by
 apply pack_lt
 intro k hk
 exact lt_trans (coord_bound (L r k) j) (by decide)
lemma legacyC_lt (U:Nat→Nat→Four)(f c:Nat)(j:Fin 6):legacyC U f c j<(2^45)^f:=by
 apply pack_lt
 intro k hk
 exact lt_trans (coord_bound (U (f-1-k) c) j) (by decide)
lemma legacyA_digit (L:Nat→Nat→Four)(f r k:Nat)(hk:k<f)(j:Fin 6):
 leftN (2^45) (legacyA L f r) k j=natCoord (L r k) j:=by
 unfold leftN digit legacyA
 rw [digit_pack (2^45) f _ (by decide) (by intro i hi;exact lt_trans (coord_bound (L r i) j) (by decide)),if_pos hk]
lemma legacyC_digit (U:Nat→Nat→Four)(f c k:Nat)(hk:k<f)(j:Fin 6):
 rightN (2^45) f (legacyC U f c) k j=natCoord (U k c) j:=by
 unfold rightN digit legacyC
 rw [digit_pack (2^45) f _ (by decide) (by intro i hi;exact lt_trans (coord_bound (U (f-1-i) c) j) (by decide)),if_pos (show f-1-k<f by omega)]
 change natCoord (U (f-1-(f-1-k)) c) j=natCoord (U k c) j
 rw [show f-1-(f-1-k)=k by omega]
lemma legacyL_eq (L:Nat→Nat→Four)(f r k:Nat)(hk:k<f):pLf (2^45) (legacyA L f) r k=L r k:=by
 have E:leftN (2^45) (legacyA L f r) k=natCoord (L r k):=funext (legacyA_digit L f r k hk)
 unfold pLf pLi
 rw [E,decode_natCoord]
lemma legacyU_eq (U:Nat→Nat→Four)(f c k:Nat)(hk:k<f):pUf (2^45) f (legacyC U f) k c=U k c:=by
 have E:rightN (2^45) f (legacyC U f c) k=natCoord (U k c):=funext (legacyC_digit U f c k hk)
 unfold pUf pUi
 rw [E,decode_natCoord]
lemma legacyA_bound (L:Nat→Nat→Four)(f r k:Nat)(hk:k<f)(j:Fin 6):leftN (2^45) (legacyA L f r) k j≤100049:=by
 rw [legacyA_digit L f r k hk j];exact (coord_bound (L r k) j).le
lemma legacyC_bound (U:Nat→Nat→Four)(f c k:Nat)(hk:k<f)(j:Fin 6):rightN (2^45) f (legacyC U f c) k j≤100049:=by
 rw [legacyC_digit U f c k hk j];exact (coord_bound (U k c) j).le
theorem legacy_packed_checks (b:RRLabel)(L U:Nat→Nat→Four)(P:Fin (nfix b)→Fin (nfix b))(hf:0<nfix b)
 (hFact:∀r:Fin (nfix b),∀c:Fin (rankWidth b),cachedMatrix b (P r) c=tailExp L U r.val c.val 0 (nfix b)):
 PackedChecks b (2^45) 100049 (legacyA L (nfix b)) (legacyC U (nfix b)) P:=by
 let f:=nfix b
 refine ⟨(fun r=>legacyA_lt L f r.val),(fun c=>legacyC_lt U f c.val),
 (fun r k j=>legacyA_bound L f r.val k.val k.isLt j),(fun c k j=>legacyC_bound U f c.val k.val k.isLt j),?_⟩
 intro r c
 have E:=nativefree_radix_channels (2^45) f 100049 (legacyA L f r.val) (legacyC U f c.val) hf (by decide) (universal_radix_bound b)
  (legacyA_lt L f r.val) (legacyC_lt U f c.val) (legacyA_bound L f r.val) (legacyC_bound U f c.val)
 have H:radixChannels (2^45) f (legacyA L f r.val) (legacyC U f c.val)=ipTail (pLi (2^45) (legacyA L f)) (pUi (2^45) f (legacyC U f)) r.val c.val 0 f:=by
  rw [ipTail_channels];exact E
 have M:decode (radixChannels (2^45) f (legacyA L f r.val) (legacyC U f c.val))=tailExp (pLf (2^45) (legacyA L f)) (pUf (2^45) f (legacyC U f)) r.val c.val 0 f:=by
  rw [H,decode_ipTail];rfl
 have T:tailExp (pLf (2^45) (legacyA L f)) (pUf (2^45) f (legacyC U f)) r.val c.val 0 f=tailExp L U r.val c.val 0 f:=by
  apply tail_change
  · intro a ha hb;exact legacyL_eq L f r.val a (by omega)
  · intro a ha hb;exact legacyU_eq U f c.val a (by omega)
 apply residue_eq_of_decode
 rw [decode_encode,M,T]
 exact hFact r c
#print axioms residue_eq_of_decode
#print axioms legacyL_eq
#print axioms legacyU_eq
#print axioms legacy_packed_checks
end RR1296D4B2AuditLegacyPackedTransport

