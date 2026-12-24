import RR1296D4B2ActualUpperBankReverse
namespace RR1296D4B2ActualUpperBankPolynomial
open Polynomial D6Tag1ActualCRT D6FormalActualPorts D6LiteralTapes RR1296D4B2ActualUpperBankReverse
variable {K:Type*}[Field K]
lemma bankPoly_cast_recover (φ:ℤ→+*K)(d:Fin 364→ℤ){n:Nat}(b:Fin n→Port (Fin 364) ℤ)(P:ℤ[X])(hP:P.natDegree<n)
 (hb:∀ k:Fin n,value φ d (b k)=φ (P.coeff k.val)):bankPoly φ d b=P.map φ:=by
 ext k
 unfold bankPoly;rw [polyOf_coeff,coeff_map]
 split_ifs with h
 · exact hb ⟨k,h⟩
 · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k),map_zero]
lemma patch_bank_g (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(hg:g.Monic)(hgd:g.natDegree=11):
 bankPoly φ d (g0Bank (patchUpper raw g a Tg Ta))=g.map φ:=by
 apply bankPoly_cast_recover φ d _ g (by omega)
 intro k
 rw [actual_g0_bank_values]
 by_cases hk:k.val<11
 · rw [dif_pos hk,patchUpper_g raw g a Tg Ta ⟨k.val,hk⟩]
 · rw [dif_neg hk,show k.val=11 by omega,←hgd,coeff_natDegree,hg.leadingCoeff,map_one]
lemma patch_bank_gt (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(hT:Tg.natDegree<9):
 bankPoly φ d (gTailBank (patchUpper raw g a Tg Ta))=Tg.map φ:=by
 apply bankPoly_cast_recover φ d _ Tg hT
 intro k;rw [(actual_upper_bank_values φ _ d).1,patchUpper_gt]
lemma patch_bank_a (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(ha:a.natDegree<33):
 bankPoly φ d (alphaBank (patchUpper raw g a Tg Ta))=a.map φ:=by
 apply bankPoly_cast_recover φ d _ a ha
 intro k;rw [(actual_upper_bank_values φ _ d).2.1,patchUpper_a]
lemma patch_bank_at (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(hT:Ta.natDegree<9):
 bankPoly φ d (alphaTailBank (patchUpper raw g a Tg Ta))=Ta.map φ:=by
 apply bankPoly_cast_recover φ d _ Ta hT
 intro k;rw [(actual_upper_bank_values φ _ d).2.2.1,patchUpper_at]
lemma patch_bank_rho (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(hd:d 274=1):
 value φ d (rhoBank (patchUpper raw g a Tg Ta))=1:=by rw [rho_274_value,patchUpper_274,hd,map_one,one_div_one]
lemma patch_bank_phi (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 33):
 value φ d (phiBank (patchUpper raw g a Tg Ta) k)=(Pi.single (32:Fin 33) (1:K) : Fin 33→K) k:=by
 rw [(actual_upper_bank_values φ _ d).2.2.2.1,patchUpper_phi]
 by_cases h:k=32
 · subst k;simp
 · have H:k.val≠32:=fun e=>h (Fin.ext e)
   simp [H,Pi.single_eq_of_ne h]
#print axioms patch_bank_g
#print axioms patch_bank_gt
#print axioms patch_bank_a
#print axioms patch_bank_at
#print axioms patch_bank_phi
end RR1296D4B2ActualUpperBankPolynomial

