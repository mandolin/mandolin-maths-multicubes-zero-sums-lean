import D6SourceSevenJetPower
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option linter.all false
namespace AtlasD6SevenActual
open Matrix Polynomial
variable {R:Type*}[CommRing R]
noncomputable def jetEval (h:Nat)(n:R)(P:R[X]):Matrix (Fin (h+1)) (Fin (h+1)) R :=
 aeval (jetX h n) P
theorem jet_cut_mul_pow (h:Nat)(n:R)(Q:R[X])(j:Fin (h+1)):
 jetEval h n (X^h*Q) 0 j=if j.val<h then 0 else Q.eval n:=by
 induction Q using Polynomial.induction_on' with
 | add f g hf hg =>
   rw [mul_add]
   simp only [jetEval,map_add,Matrix.add_apply]
   change jetEval h n (X^h*f) 0 j+jetEval h n (X^h*g) 0 j=_
   rw [hf,hg]
   by_cases hj:j.val<h <;> simp [hj]
 | monomial k c =>
   rw [show X^h*monomial k c=monomial (h+k) c by rw [←C_mul_X_pow_eq_monomial,←C_mul_X_pow_eq_monomial];ring]
   unfold jetEval
   rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,jet_pow_row]
   rw [Polynomial.eval_monomial]
   by_cases hj:j.val<h
   · simp [hj,show h+k≠j.val by omega]
   · simp [hj,show h≤h+k by omega]
#print axioms jet_cut_mul_pow
end AtlasD6SevenActual
