import D6SourceCoefficientMultipointTree
import Mathlib.RingTheory.AdjoinRoot
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial
noncomputable section
theorem EvalTree.poly_natDegree (t:EvalTree):t.poly.natDegree=t.points.length:=by
 induction t with
 | leaf e=>exact Polynomial.natDegree_X_sub_C e
 | node a b ha hb=>
   simp only [EvalTree.poly,EvalTree.points,List.length_append]
   rw [Polynomial.natDegree_mul (a.poly_monic.ne_zero) (b.poly_monic.ne_zero),ha,hb]
theorem EvalTree.points_nonempty (t:EvalTree):0<t.points.length:=by
 induction t with
 | leaf e=>simp [EvalTree.points]
 | node a b ha hb=>simp only [EvalTree.points,List.length_append];omega
theorem EvalTree.poly_ne_one (t:EvalTree):t.poly≠1:=by
 intro h
 have hh:=t.poly_natDegree
 rw [h,Polynomial.natDegree_one] at hh
 have hp:=t.points_nonempty
 omega
theorem EvalTree.poly_degree_ne_zero (t:EvalTree):t.poly.degree≠0:=by
 rw [Polynomial.degree_eq_natDegree t.poly_monic.ne_zero,t.poly_natDegree]
 exact_mod_cast Nat.ne_of_gt t.points_nonempty
instance evalTreeNontrivial (t:EvalTree):Nontrivial (AdjoinRoot t.poly):=
 AdjoinRoot.nontrivial _ t.poly_degree_ne_zero
def quotientRep (t:EvalTree)(a:AdjoinRoot t.poly):Polynomial ℤ:=
 AdjoinRoot.modByMonicHom t.poly_monic a
theorem quotientRep_mk (t:EvalTree)(p:Polynomial ℤ):
 quotientRep t (AdjoinRoot.mk t.poly p)=p %ₘ t.poly:=AdjoinRoot.modByMonicHom_mk t.poly_monic p
theorem quotientRep_exact (t:EvalTree)(a:AdjoinRoot t.poly):
 AdjoinRoot.mk t.poly (quotientRep t a)=a:=AdjoinRoot.mk_leftInverse t.poly_monic a
theorem quotientRep_degree (t:EvalTree)(a:AdjoinRoot t.poly):
 (quotientRep t a).natDegree<t.points.length:=by
 induction a using AdjoinRoot.induction_on with
 | ih p=>rw [quotientRep_mk,←t.poly_natDegree];exact Polynomial.natDegree_modByMonic_lt _ t.poly_monic t.poly_ne_one
theorem quotientRep_add (t:EvalTree)(a b:AdjoinRoot t.poly):
 quotientRep t (a+b)=(quotientRep t a+quotientRep t b)%ₘ t.poly:=by
 rw [←quotientRep_mk t, map_add,quotientRep_exact,quotientRep_exact]
theorem quotientRep_mul (t:EvalTree)(a b:AdjoinRoot t.poly):
 quotientRep t (a*b)=(quotientRep t a*quotientRep t b)%ₘ t.poly:=by
 rw [←quotientRep_mk t,map_mul,quotientRep_exact,quotientRep_exact]
theorem quotientRep_neg (t:EvalTree)(a:AdjoinRoot t.poly):
 quotientRep t (-a)=(-quotientRep t a)%ₘ t.poly:=by
 rw [←quotientRep_mk t,map_neg,quotientRep_exact]
def quotientEval (t:EvalTree)(e:ℤ)(he:e∈t.points):AdjoinRoot t.poly→+*ℤ:=
 AdjoinRoot.lift (RingHom.id ℤ) e (by simpa using t.poly_eval_zero e he)
theorem quotientEval_mk (t:EvalTree)(e:ℤ)(he:e∈t.points):
 (quotientEval t e he).comp (AdjoinRoot.mk t.poly)=Polynomial.evalRingHom e:=by
 apply RingHom.ext
 intro p
 simp [quotientEval]
theorem quotientEval_rep (t:EvalTree)(e:ℤ)(he:e∈t.points)(a:AdjoinRoot t.poly):
 Polynomial.eval e (quotientRep t a)=quotientEval t e he a:=by
 change (Polynomial.evalRingHom e) (quotientRep t a)=_ 
 rw [←DFunLike.congr_fun (quotientEval_mk t e he) (quotientRep t a)]
 change quotientEval t e he (AdjoinRoot.mk t.poly (quotientRep t a))=_
 rw [quotientRep_exact]
#print axioms EvalTree.poly_natDegree
#print axioms quotientRep_degree
#print axioms quotientRep_add
#print axioms quotientRep_mul
#print axioms quotientRep_neg
#print axioms quotientEval_mk
#print axioms quotientEval_rep
end
end AtlasD6SourceMultiCRT



