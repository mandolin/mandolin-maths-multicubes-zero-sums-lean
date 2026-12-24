import D6SourceSevenJetCut
set_option linter.all false
namespace AtlasD6SevenActual
open Matrix Polynomial
variable {R:Type*}[CommRing R]
theorem jet_pow_lower_zero (h:Nat)(n:R)(k:Nat)(i j:Fin (h+1))(hj:j.val < i.val):
 (jetX h n ^ k) i j=0:=by
 induction k generalizing j with
 | zero =>
   rw [pow_zero,Matrix.one_apply,if_neg]
   intro e
   subst j
   omega
 | succ k ih =>
   rw [pow_succ,jet_mul_entry]
   have h1 : ¬ j.val=h:=by omega
   rw [if_neg h1,add_zero]
   by_cases hh:j.val=0
   · simp [hh]
   · rw [dif_neg hh,ih _ (by change j.val-1 < i.val;omega)]
theorem jetEval_lower_zero (h:Nat)(n:R)(P:R[X])(i j:Fin (h+1))(hj:j.val < i.val):
 jetEval h n P i j=0:=by
 induction P using Polynomial.induction_on' with
 | add f g hf hg =>
   simp only [jetEval,map_add,Matrix.add_apply]
   change jetEval h n f i j+jetEval h n g i j=_
   rw [hf,hg,add_zero]
 | monomial k a =>
   unfold jetEval
   rw [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Matrix.smul_apply,jet_pow_lower_zero _ _ _ _ _ hj,smul_zero]
theorem restricted_mul (h:Nat)(A B:Matrix (Fin (h+1)) (Fin (h+1)) R)
 (ha:∀i j:Fin (h+1),j.val < i.val→A i j=0)
 (hb:∀i j:Fin (h+1),j.val < i.val→B i j=0)(i j:Fin (h+1)):
 (A*B) i j=∑ k ∈ Finset.univ.filter (fun k:Fin (h+1)=>i.val≤k.val∧k.val≤j.val), A i k*B k j:=by
 rw [Matrix.mul_apply,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro k hk
 by_cases hr:i.val≤k.val∧k.val≤j.val
 · simp [hr]
 · rw [if_neg hr]
   by_cases hi:k.val < i.val
   · rw [ha _ _ hi,zero_mul]
   · have hj:j.val < k.val:=by omega
     rw [hb _ _ hj,mul_zero]
#print axioms jetEval_lower_zero
#print axioms restricted_mul
end AtlasD6SevenActual

