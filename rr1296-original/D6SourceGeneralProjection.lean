import D6SourceGeneralStagePorts
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6ActualMovingTwo D6PhysicalProjectionZ
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
def projectionRGeneral (d:Fin 364→A)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(k:Fin (2*r+3)):PT:=
 pAdd d (mulTape d b b k.val) (pNeg (mulTape d a c k.val))
def projectionBGeneral (d:Fin 364→A)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(k:Fin (2*r+5)):PT:=
 let c2:=fun j:Fin (r+r-1)=>mulTape d c c j.val
 pAdd d (mulTape d poleP c2 k.val) (pNeg (mulTape d a b k.val))
lemma projectionGeneral_tag1 (d:Fin 364→A)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT):
 projectionRGeneral d 8 a b c=projectionR d a b c ∧ projectionBGeneral d 8 a b c=BTape d a b c:=⟨rfl,rfl⟩
lemma mulTape_high_zero (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0){n m:Nat}(a:Fin n→PT)(b:Fin m→PT)(k:Nat)(h:n+m-1≤k):
 value φ d (mulTape d a b k)=0:=by
 rw [mulTape_value φ d hd]
 apply Finset.sum_eq_zero
 intro i hi
 apply Finset.sum_eq_zero
 intro j hj
 rw [if_neg (show i.val+j.val≠k by omega)]
theorem projectionRGeneral_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT):
 pol φ d (projectionRGeneral d r a b c)=(pol φ d b)^2-pol φ d a*pol φ d c:=by
 unfold pol
 rw [pow_two]
 ext k
 rw [polyOf_coeff,coeff_sub,←mulTape_coeff φ d hd b b k,←mulTape_coeff φ d hd a c k]
 by_cases hk:k<2*r+3
 · rw [dif_pos hk];simp [projectionRGeneral,Function.comp_apply,value_add φ d _ _ hd,value_neg,sub_eq_add_neg]
 · rw [dif_neg hk,mulTape_high_zero φ d hd b b k (by omega),mulTape_high_zero φ d hd a c k (by omega),sub_zero]
theorem projectionBGeneral_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(r:Nat)(hr:0<r)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT):
 pol φ d (projectionBGeneral d r a b c)=GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b:=by
 unfold pol
 have hP:polyOf (value φ d∘(poleP:Fin 7→PT))=GammaActualLowerTerminal.P:=pole_P_physical φ d
 let c2:=fun j:Fin (r+r-1)=>mulTape d c c j.val
 have hC:=full_mul_tape φ d hd c c
 change polyOf (value φ d∘c2)=_ at hC
 rw [←hP,pow_two,←hC]
 ext k
 rw [polyOf_coeff,coeff_sub,←mulTape_coeff φ d hd a b k,←mulTape_coeff φ d hd poleP c2 k]
 by_cases hk:k<2*r+5
 · rw [dif_pos hk];simp only [Function.comp_apply,projectionBGeneral,value_add φ d _ _ hd,value_neg,sub_eq_add_neg,c2]
 · rw [dif_neg hk,mulTape_high_zero φ d hd poleP c2 k (by omega),mulTape_high_zero φ d hd a b k (by omega),sub_zero]
#print axioms projectionRGeneral_value
#print axioms projectionBGeneral_value
end AtlasD6SourceCell
