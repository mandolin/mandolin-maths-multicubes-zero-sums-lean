import D6SourceSevenJetCutComposition
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial Matrix
variable {R T:Type*}[CommRing R][CommRing T]
theorem realJetCut_add (h:Nat)(n:R)(P Q:R[X]):realJetCut h n (P+Q)=realJetCut h n P+realJetCut h n Q:=by
 simp [realJetCut,jetEval,map_add,Matrix.add_apply]
theorem realJetCut_monomial (h:Nat)(n:R)(k:Nat)(c:R):
 realJetCut h n (monomial k c) = if h≤k then c*n^(k-h) else 0:=by
 unfold realJetCut jetEval
 rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,jet_pow_row]
 by_cases hk:h≤k <;> simp [hk]
theorem map_realJetCut (f:R→+*T)(h:Nat)(n:R)(P:R[X]):
 f (realJetCut h n P)=realJetCut h (f n) (P.map f):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq => rw [realJetCut_add,map_add,hp,hq,Polynomial.map_add,realJetCut_add]
 | monomial k c =>
   rw [Polynomial.map_monomial,realJetCut_monomial,realJetCut_monomial]
   by_cases hk:h≤k <;> simp [hk]
theorem map_divX_exact (f:R→+*T)(P:R[X]):P.divX.map f=(P.map f).divX:=by
 ext k
 simp [coeff_divX,coeff_map]
theorem map_eval_exact (f:R→+*T)(n:R)(P:R[X]):f (P.eval n)=(P.map f).eval (f n):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq => rw [Polynomial.map_add,Polynomial.eval_add,Polynomial.eval_add,map_add,hp,hq]
 | monomial k c => rw [Polynomial.map_monomial,Polynomial.eval_monomial,Polynomial.eval_monomial,map_mul,map_pow]
#print axioms realJetCut_monomial
#print axioms map_realJetCut
#print axioms map_divX_exact
#print axioms map_eval_exact
end AtlasD6SevenActual

