import RR1296D4B2AuditFourAlgebra
namespace RR1296D4B2AuditFourAdd
open RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra
def qadd (x y:Q):Q:=(x.1+y.1,x.2+y.2)
def fourAdd (a b:Four):Four:=⟨a.plus+b.plus,a.minus+b.minus,qadd a.qp b.qp,qadd a.qm b.qm⟩
lemma four_add_zero (a:Four):fourAdd a zeroF=a:=by
 cases a with
 |mk p m qp qm=>cases qp;cases qm;simp [fourAdd,zeroF,qadd]
lemma four_zero_add (a:Four):fourAdd zeroF a=a:=by
 cases a with
 |mk p m qp qm=>cases qp;cases qm;simp [fourAdd,zeroF,qadd]
lemma four_mul_zero (a:Four):fourMul a zeroF=zeroF:=by
 cases a with
 |mk p m qp qm=>cases qp;cases qm;simp[fourMul,zeroF,qmul]
lemma four_zero_mul (a:Four):fourMul zeroF a=zeroF:=by rw [four_comm,four_mul_zero]
lemma four_one_mul (a:Four):fourMul oneF a=a:=by rw [four_comm,four_one]
lemma four_sub_add_cancel (a b:Four):fourSub (fourAdd a b) a=b:=by
 cases a with
 | mk p m qp qm =>
  cases b with
  |mk p' m' qp' qm'=>cases qp;cases qm;cases qp';cases qm';simp [fourSub,fourAdd,qsub,qadd]
lemma fourAdd_assoc (a b c:Four):fourAdd (fourAdd a b) c=fourAdd a (fourAdd b c):=by
 cases a;cases b;cases c
 simp [fourAdd,qadd,add_assoc]
#print axioms four_add_zero
#print axioms four_mul_zero
#print axioms four_sub_add_cancel
#print axioms fourAdd_assoc
end RR1296D4B2AuditFourAdd
