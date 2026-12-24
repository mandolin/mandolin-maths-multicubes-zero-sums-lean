import RR1296D4B2AuditFourArithmetic
namespace RR1296D4B2AuditFourAlgebra
open RR1296D4B2MasterModSample RR1296D4B2AuditFourArithmetic RR1296D4B2PivotAuditQuadratic
def oneF:Four:=⟨1,1,(1,0),(1,0)⟩
def zeroF:Four:=⟨0,0,(0,0),(0,0)⟩
lemma four_comm (a b:Four):fourMul a b=fourMul b a:=by
 cases a;cases b
 simp [fourMul,qmul]
 ring <;> simp
lemma four_assoc (a b c:Four):fourMul (fourMul a b) c=fourMul a (fourMul b c):=by
 cases a;cases b;cases c
 simp [fourMul,qmul]
 ring <;> simp
lemma four_one (a:Four):fourMul a oneF=a:=by
 cases a with
 |mk p m qp qm=>cases qp;cases qm;simp [oneF,fourMul,qmul]
lemma four_distrib (a b c:Four):fourMul a (fourSub b c)=fourSub (fourMul a b) (fourMul a c):=by
 cases a;cases b;cases c
 simp [fourMul,fourSub,qmul,qsub]
 ring <;> simp
lemma qmul_zero (a:Q):qmul a (0,0)=(0,0):=by cases a;simp[qmul]
lemma qmul_zero_left (a:Q):qmul (0,0) a=(0,0):=by cases a;simp[qmul]
lemma qmul_comm (a b:Q):qmul a b=qmul b a:=by
 cases a;cases b;simp[qmul];ring <;> simp
lemma qmul_assoc (a b c:Q):qmul (qmul a b) c=qmul a (qmul b c):=by
 cases a;cases b;cases c;simp[qmul];ring <;> simp
lemma qmul_one (a:Q):qmul a (1,0)=a:=by cases a;simp[qmul]
lemma qmul_nonzero (a b:Q)(ha:a≠(0,0))(hb:b≠(0,0)):qmul a b≠(0,0):=by
 have h:a.1≠0∨a.2≠0:=by
  by_contra H
  push_neg at H
  exact ha (Prod.ext H.1 H.2)
 let ai:Q:=((a.1-a.2)/(a.1^2-a.1*a.2+a.2^2),-a.2/(a.1^2-a.1*a.2+a.2^2))
 have hi:qmul a ai=(1,0):=by
  apply Prod.ext
  · exact (quadratic_inverse_pair a.1 a.2 h).1
  · exact (quadratic_inverse_pair a.1 a.2 h).2
 intro e
 have E:=congrArg (fun z=>qmul z ai) e
 rw [qmul_assoc,qmul_comm b ai,←qmul_assoc,hi,qmul_comm (1,0),qmul_one,qmul_zero_left] at E
 exact hb E
#print axioms four_assoc
#print axioms four_distrib
#print axioms qmul_nonzero
end RR1296D4B2AuditFourAlgebra

