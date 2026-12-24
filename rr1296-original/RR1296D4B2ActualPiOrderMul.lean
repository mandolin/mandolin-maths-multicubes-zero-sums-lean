import RR1296D4B2ActualRawWitnessCompleteStart
namespace RR1296D4B2ActualPiOrderMul
open AtlasIntegralBasis
open scoped BigOperators
variable {O : Type*} [CommRing O]
def piEval (p:O) (x:Fin 6→ℤ) : O := ∑ i : Fin 6,(x i:O)*p^i.val
lemma piEval_newMul (p:O) (hp:p^6+2*p^3+2=0) (x y:Fin 6→ℤ) :
    piEval p (newMul x y)=piEval p x*piEval p y := by
  have h6 : p^6= -2*p^3-2 := by linear_combination hp
  have h7 : p^7= -2*p^4-2*p := by linear_combination p*hp
  have h8 : p^8= -2*p^5-2*p^2 := by linear_combination p^2*hp
  have h9 : p^9=2*p^3+4 := by linear_combination p^3*hp-2*hp
  have h10 : p^10=2*p^4+4*p := by linear_combination p^4*hp-2*p*hp
  simp [piEval,newMul,Fin.sum_univ_succ]
  ring_nf
  simp only [h6,h7,h8,h9,h10]
  ring
lemma piEval_one (p:O) : piEval p AtlasSix.one6=1 := by simp [piEval,AtlasSix.one6,Fin.sum_univ_succ]
lemma piEval_add (p:O) (x y:Fin 6→ℤ) : piEval p (x+y)=piEval p x+piEval p y := by
  simp [piEval,Int.cast_add,add_mul,Finset.sum_add_distrib]
lemma piEval_smul (p:O) (a:ℤ) (x:Fin 6→ℤ) : piEval p (a • x)=(a:O)*piEval p x := by
  simp [piEval,Finset.mul_sum,Int.cast_mul,smul_eq_mul,mul_assoc]
#print axioms piEval_newMul
#print axioms piEval_one
end RR1296D4B2ActualPiOrderMul

