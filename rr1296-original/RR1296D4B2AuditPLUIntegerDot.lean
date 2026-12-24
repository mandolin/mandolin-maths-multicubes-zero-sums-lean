import RR1296D4B2AuditPLUTail
namespace RR1296D4B2AuditPLUIntegerDot
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAdd RR1296D4B2AuditFourAlgebra RR1296D4B2AuditPLUTail RR1296D4B2MasterModSample
structure IPack where
  p : Int
  m : Int
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Inhabited, DecidableEq
def ipZero : IPack := ⟨0,0,0,0,0,0⟩
def ipAdd (a b : IPack) : IPack := ⟨a.p+b.p,a.m+b.m,a.x+b.x,a.y+b.y,a.z+b.z,a.w+b.w⟩
def ipMul (a b : IPack) : IPack :=
 ⟨a.p*b.p,a.m*b.m,a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x-a.y*b.y,
   a.z*b.z-a.w*b.w,a.z*b.w+a.w*b.z-a.w*b.w⟩
def decode (a:IPack):Four:=⟨(a.p:Sample),(a.m:Sample),((a.x:Sample),(a.y:Sample)),((a.z:Sample),(a.w:Sample))⟩
lemma decode_zero: decode ipZero=zeroF:=by rfl
lemma decode_add (a b:IPack):decode (ipAdd a b)=fourAdd (decode a) (decode b):=by
 simp [decode,ipAdd,fourAdd,qadd]
lemma decode_mul (a b:IPack):decode (ipMul a b)=fourMul (decode a) (decode b):=by
 simp [decode,ipMul,fourMul,qmul]
def ipTail (L U:Nat→Nat→IPack) (r c:Nat):Nat→Nat→IPack
 | k,0=>ipZero
 | k,n+1=>ipAdd (ipMul (L r k) (U k c)) (ipTail L U r c (k+1) n)
lemma decode_ipTail (L U:Nat→Nat→IPack) (r c k n:Nat):
 decode (ipTail L U r c k n)=tailExp (fun r c=>decode (L r c)) (fun r c=>decode (U r c)) r c k n:=by
 induction n generalizing k with
 |zero=>rfl
 |succ n ih=>rw [ipTail,tailExp,decode_add,decode_mul,ih]
def ipResidue (a:IPack):IPack:=
 ⟨a.p%100049,a.m%100049,a.x%100049,a.y%100049,a.z%100049,a.w%100049⟩
lemma decode_of_residue (a b:IPack) (h:ipResidue a=ipResidue b):decode a=decode b:=by
 have hp:=congrArg IPack.p h
 have hm:=congrArg IPack.m h
 have hx:=congrArg IPack.x h
 have hy:=congrArg IPack.y h
 have hz:=congrArg IPack.z h
 have hw:=congrArg IPack.w h
 have P : (a.p:Sample)=(b.p:Sample):=(ZMod.intCast_eq_intCast_iff' a.p b.p 100049).2 hp
 have M : (a.m:Sample)=(b.m:Sample):=(ZMod.intCast_eq_intCast_iff' a.m b.m 100049).2 hm
 have X : (a.x:Sample)=(b.x:Sample):=(ZMod.intCast_eq_intCast_iff' a.x b.x 100049).2 hx
 have Y : (a.y:Sample)=(b.y:Sample):=(ZMod.intCast_eq_intCast_iff' a.y b.y 100049).2 hy
 have Z : (a.z:Sample)=(b.z:Sample):=(ZMod.intCast_eq_intCast_iff' a.z b.z 100049).2 hz
 have W : (a.w:Sample)=(b.w:Sample):=(ZMod.intCast_eq_intCast_iff' a.w b.w 100049).2 hw
 unfold decode
 rw[P,M,X,Y,Z,W]
lemma checked_ipTail (L U:Nat→Nat→IPack) (r c k n:Nat) (a:IPack)
 (h:ipResidue a=ipResidue (ipTail L U r c k n)):
 decode a=tailExp (fun r c=>decode (L r c)) (fun r c=>decode (U r c)) r c k n:=by
 rw [←decode_ipTail]
 exact decode_of_residue a _ h
def encode (a:Four):IPack:=
 ⟨a.plus.val,a.minus.val,a.qp.1.val,a.qp.2.val,a.qm.1.val,a.qm.2.val⟩
lemma decode_encode (a:Four):decode (encode a)=a:=by
 cases a with
 |mk p m qp qm=>
  cases qp;cases qm
  simp [decode,encode,Int.cast_natCast,ZMod.natCast_zmod_val]
lemma checked_four_tail (L U:Nat→Nat→Four) (r c k n:Nat) (a:Four)
 (h:ipResidue (encode a)=ipResidue (ipTail (fun r c=>encode (L r c)) (fun r c=>encode (U r c)) r c k n)):
 a=tailExp L U r c k n:=by
 have H:=checked_ipTail (fun r c=>encode (L r c)) (fun r c=>encode (U r c)) r c k n (encode a) h
 simpa only [decode_encode] using H
#print axioms decode_encode
#print axioms checked_four_tail
#print axioms decode_add
#print axioms decode_mul
#print axioms decode_ipTail
#print axioms decode_of_residue
#print axioms checked_ipTail
end RR1296D4B2AuditPLUIntegerDot


