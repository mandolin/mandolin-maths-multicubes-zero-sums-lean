import D6SourceCoefficientSremReciprocalExact
set_option linter.all false
namespace D6SharedReciprocal
open Polynomial AtlasD6Aux D6RationalStartupAST
variable {R:Type*}[CommRing R][Nontrivial R][DecidableEq R]
theorem tr_coeff_ge (n:Nat)(p:Polynomial R)(i:Nat)(hi : n ≤ i):(tr n p).coeff i=0:=by
 have hd: (tr n p).degree < (X^n:Polynomial R).degree:=degree_modByMonic_lt p (monic_X_pow n)
 rw [degree_X_pow] at hd
 exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hd (by exact_mod_cast hi))
theorem quotient80_poly_eq (a b c d:Fin 81→R)(e:Fin 82→R)(h0:e 0=1):
 quotient80 (numerator a b c d) (ofFn 82 e)=ofFn 80 (sremBank80 a b c d e):=by
 ext i
 by_cases hi:i<80
 · rw [quotient_rec a b c d e h0 i hi,ofFn_coeff_eq_val_of_lt _ hi,sremBank80_eq]
 · rw [ofFn_coeff_eq_zero_of_ge (n:=80) (i:=i) _ (by omega)]
   exact tr_coeff_ge 80 _ _ (by omega)
theorem auditTailSame (a b c d:Fin 81→R)(e:Fin 82→R)(h0:e 0=1):
 numerator a b c d-quotient80 (numerator a b c d) (ofFn 82 e)*ofFn 82 e =
 numerator a b c d-ofFn 80 (sremBank80 a b c d e)*ofFn 82 e:=by
 rw [quotient80_poly_eq _ _ _ _ _ h0]
theorem auditTailIff (a b c d:Fin 81→R)(e:Fin 82→R)(h0:e 0=1):
 (∀i:Fin 81,(numerator a b c d-quotient80 (numerator a b c d) (ofFn 82 e)*ofFn 82 e).coeff (i.val+80)=0)↔
 (∀i:Fin 81,(numerator a b c d-ofFn 80 (sremBank80 a b c d e)*ofFn 82 e).coeff (i.val+80)=0):=by
 rw [auditTailSame _ _ _ _ _ h0]
#print axioms quotient80_poly_eq
#print axioms auditTailIff
end D6SharedReciprocal

