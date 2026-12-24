import D6SourceCoefficientSremReciprocalExact
import D6SourceCoefficientSremSparseAdaptive
set_option linter.all false
namespace D6SharedReciprocal
open Polynomial
variable {R:Type*}[CommRing R][DecidableEq R]
def scatterCoeff {m n:Nat}(a:Fin m→R)(b:Fin n→R)(i:Nat):R:=
 ∑ j ∈ Finset.univ.filter (fun j=>a j≠0),
   ∑ k ∈ Finset.univ.filter (fun k=>b k≠0),
     if j.val+k.val=i then a j*b k else 0
theorem scatterCoeff_poly {m n:Nat}(a:Fin m→R)(b:Fin n→R)(i:Nat):
 scatterCoeff a b i=(ofFn m a*ofFn n b).coeff i:=by
 rw [ofFn_eq_sum_monomial,ofFn_eq_sum_monomial,Finset.sum_mul]
 simp only [Finset.mul_sum,finsetSum_coeff,monomial_mul_monomial,coeff_monomial]
 unfold scatterCoeff
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro j _
 by_cases hj:a j=0
 · simp [hj]
 · simp only [hj,ne_eq,not_false_eq_true,if_true,Finset.sum_filter]
   apply Finset.sum_congr rfl
   intro k _
   by_cases hk:b k=0
   · simp [hk]
   · simp [hk,eq_comm]
theorem scatterNumerator_coeff (a b c d:Fin 81→R)(i:Nat):
 scatterCoeff a b i-scatterCoeff c d i=(numerator a b c d).coeff i:=by
 rw [scatterCoeff_poly,scatterCoeff_poly,numerator,coeff_sub]
def scatterSparseNext (a b c d:Fin 81→R)(e:Fin 82→R)(n:Nat)(p:Vector R n):R:=
 scatterCoeff a b n-scatterCoeff c d n -
 D6RationalStartupAST.sparseProductSum (fun j:Fin n=>p[j.val]'j.isLt) (fun j=>AtlasD6Aux.coef81 e (n-j.val))
theorem scatterSparseNext_eq (a b c d:Fin 81→R)(e:Fin 82→R)(n:Nat)(p:Vector R n):
 scatterSparseNext a b c d e n p=D6RationalStartupAST.sremNext a b c d e n p:=by
 rw [scatterSparseNext,scatterNumerator_coeff,numerator_coeff,D6RationalStartupAST.sparseProductSum_eq]
 rfl
#print axioms scatterSparseNext_eq
#print axioms scatterCoeff_poly
#print axioms scatterNumerator_coeff
end D6SharedReciprocal


