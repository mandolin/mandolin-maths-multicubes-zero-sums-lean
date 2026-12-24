import RR1296D4B2AuditComputableMatrix
namespace RR1296D4B2AuditFourArithmetic
open RR1296D4B2MasterModSample RR1296D4B2PivotAuditNormFactors RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualPivotScalarReduction
abbrev Q:=Sample×Sample
def qmul (x y:Q):Q:=(x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1-x.2*y.2)
def qsub (x y:Q):Q:=(x.1-y.1,x.2-y.2)
structure Four where
 plus : Sample
 minus : Sample
 qp : Q
 qm : Q
 deriving Inhabited
def liftFour (a:Fin 6→Sample):Four:=
 let p:=scaled a I
 let m:=scaled a (-I)
 ⟨lin p,lin m,(qx p,qy p),(qx m,qy m)⟩
def fourMul (x y:Four):Four:=⟨x.plus*y.plus,x.minus*y.minus,qmul x.qp y.qp,qmul x.qm y.qm⟩
def fourSub (x y:Four):Four:=⟨x.plus-y.plus,x.minus-y.minus,qsub x.qp y.qp,qsub x.qm y.qm⟩
def allUnits (x:Four):Bool:=
 decide (x.plus≠0 ∧ (x.qp.1≠0∨x.qp.2≠0) ∧ x.minus≠0 ∧ (x.qm.1≠0∨x.qm.2≠0))
lemma liftFour_units (a:RR1296D4B2MasterRawSixEval.Raw):
 allUnits (liftFour (reduceRaw a))=true↔fourGood a:=by
 unfold allUnits liftFour fourGood
 constructor
 · intro h;exact of_decide_eq_true h
 · intro h;exact decide_eq_true h
lemma liftFour_plus (a:RR1296D4B2MasterRawSixEval.Raw):
 (liftFour (reduceRaw a)).plus=modRaw a:=by simp [liftFour,lin,scaled,reduceRaw,modRaw,I,U];ring
#print axioms liftFour_units
#print axioms liftFour_plus
end RR1296D4B2AuditFourArithmetic


