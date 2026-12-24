import RR1296D4B2AuditFourAlgebra
namespace RR1296D4B2AuditFourUnits
open RR1296D4B2MasterModSample RR1296D4B2AuditFourArithmetic RR1296D4B2AuditFourAlgebra
lemma pair_ne (a:Q):a≠(0,0)↔a.1≠0∨a.2≠0:=by
 cases a with
 |mk x y=>by_cases hx:x=0 <;> simp [hx]
lemma units_spec (a:Four):allUnits a=true↔a.plus≠0∧a.qp≠(0,0)∧a.minus≠0∧a.qm≠(0,0):=by
 unfold allUnits
 rw [pair_ne,pair_ne]
 constructor
 · intro h;exact of_decide_eq_true h
 · intro h;exact decide_eq_true h
lemma units_one:allUnits oneF=true:=by decide +kernel
lemma units_mul (a b:Four)(ha:allUnits a=true)(hb:allUnits b=true):allUnits (fourMul a b)=true:=by
 rw [units_spec] at ha hb ⊢
 exact ⟨mul_ne_zero ha.1 hb.1,qmul_nonzero _ _ ha.2.1 hb.2.1,mul_ne_zero ha.2.2.1 hb.2.2.1,qmul_nonzero _ _ ha.2.2.2 hb.2.2.2⟩
lemma units_mul_right (a b:Four)(h:allUnits (fourMul a b)=true):allUnits b=true:=by
 rw [units_spec] at h ⊢
 refine ⟨?_,?_,?_,?_⟩
 · intro z;apply h.1;change a.plus*b.plus=0;rw[z,mul_zero]
 · intro z;apply h.2.1;change qmul a.qp b.qp=(0,0);rw[z,qmul_zero]
 · intro z;apply h.2.2.1;change a.minus*b.minus=0;rw[z,mul_zero]
 · intro z;apply h.2.2.2;change qmul a.qm b.qm=(0,0);rw[z,qmul_zero]
lemma units_canonical_zero (s a:Four)(hs:allUnits s=true):(fourMul s a).plus=0↔a.plus=0:=by
 change s.plus*a.plus=0↔a.plus=0
 rw [mul_eq_zero]
 have H: s.plus≠0:=(units_spec s).mp hs|>.1
 simp [H]
#print axioms units_mul
#print axioms units_mul_right
#print axioms units_canonical_zero
end RR1296D4B2AuditFourUnits

