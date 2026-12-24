import D6SourceCoefficientSremSharedReciprocal
set_option linter.all false
namespace D6SharedReciprocal
open Polynomial AtlasD6Aux
variable {R:Type*}[CommRing R][DecidableEq R]
theorem coeff81 (a:Fin 81→R)(i:Nat):(ofFn 81 a).coeff i=coef80 a i:=by
 by_cases h:i<81
 · rw [ofFn_coeff_eq_val_of_lt _ h];simp [coef80,h]
 · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)];simp [coef80,h]
theorem coeff82 (a:Fin 82→R)(i:Nat):(ofFn 82 a).coeff i=coef81 a i:=by
 by_cases h:i<82
 · rw [ofFn_coeff_eq_val_of_lt _ h];simp [coef81,h]
 · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)];simp [coef81,h]
theorem coeff_mul_fin (p q:Polynomial R)(i:Nat):
 (p*q).coeff i=∑ j:Fin (i+1),p.coeff j.val*q.coeff (i-j.val):=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 exact (Fin.sum_univ_eq_sum_range (fun j=>p.coeff j*q.coeff (i-j)) (i+1)).symm
noncomputable def numerator (a b c d:Fin 81→R):Polynomial R:=ofFn 81 a*ofFn 81 b-ofFn 81 c*ofFn 81 d
theorem numerator_coeff (a b c d:Fin 81→R)(i:Nat):
 (numerator a b c d).coeff i=∑ j:Fin (i+1),(coef80 a j.val*coef80 b (i-j.val)-coef80 c j.val*coef80 d (i-j.val)):=by
 simp [numerator,coeff_sub,coeff_mul_fin,coeff81,Finset.sum_sub_distrib]
theorem quotient_rec (a b c d:Fin 81→R)(e:Fin 82→R)(h0:e 0=1)(i:Nat)(hi:i<80):
 (quotient80 (numerator a b c d) (ofFn 82 e)).coeff i=sremReg a b c d e i:=by
 let N:=numerator a b c d
 let E:=ofFn 82 e
 let q:=quotient80 N E
 have hE:E.coeff 0=1:=by rw [show E.coeff 0=e 0 from ofFn_coeff_eq_val_of_lt (n:=82) (i:=0) _ (by decide),h0]
 have hs:∀k<80,q.coeff k=sremReg a b c d e k:=by
   intro k
   induction k using Nat.strong_induction_on with
   | h k ih=>
     intro hk
     have h:=quotient80_coeff_mul N E hE k hk
     change (q*E).coeff k=N.coeff k at h
     rw [coeff_mul_fin,Fin.sum_univ_castSucc] at h
     simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self,hE,mul_one] at h
     rw [show N.coeff k=(numerator a b c d).coeff k from rfl,numerator_coeff] at h
     have hsum: (∑ j:Fin k,q.coeff j.val*E.coeff (k-j.val))=
       ∑ j:Fin k,sremReg a b c d e j.val*coef81 e (k-j.val):=by
       apply Finset.sum_congr rfl
       intro j _
       rw [ih j.val j.isLt (by omega)]
       rw [show E.coeff (k-j.val)=coef81 e (k-j.val) from coeff82 _ _]
     rw [hsum] at h
     rw [sremReg]
     rw [←h]
     ring
 exact hs i hi
noncomputable def sremWithInverse (a b c d:Fin 81→R)(h:Polynomial R):Fin 80→R:=
 fun i=>(tr 80 (numerator a b c d*h)).coeff i.val
theorem sremWithInverse_eq (a b c d:Fin 81→R)(e:Fin 82→R)(h0:e 0=1):
 sremWithInverse a b c d (inverse (ofFn 82 e) 7)=D6RationalStartupAST.sremBank80 a b c d e:=by
 funext i
 rw [D6RationalStartupAST.sremBank80_eq]
 exact quotient_rec a b c d e h0 i.val i.isLt
#print axioms quotient_rec
#print axioms sremWithInverse_eq
end D6SharedReciprocal

