import D6GenericLabelABC
import D6PhysicalProjectionZ
set_option linter.all false
namespace AtlasD6GenericLabelProjection
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalProjectionCenters D6ActualMovingTwo D6PhysicalProjectionZ
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def label_R (n:Nat)(d:Fin 364→A)(a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT)(k:Fin (2*n-3)):PT:=
 pAdd d (mulTape d b b k.val) (pNeg (mulTape d a c k.val))
def label_B (n:Nat)(d:Fin 364→A)(a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT)(k:Fin (2*n-1)):PT:=
 let c2:=fun i:Fin ((n-3)+(n-3)-1)=>mulTape d c c i.val
 pAdd d (mulTape d poleP c2 k.val) (pNeg (mulTape d a b k.val))
theorem label_R_value (n:Nat)(hn:9≤n)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT):
 polyOf (value φ d ∘label_R n d a b c)=(polyOf (value φ d ∘ b))^2-polyOf (value φ d ∘a)*polyOf (value φ d ∘c):=by
 ext k
 rw [polyOf_coeff,coeff_sub,pow_two,←mulTape_coeff φ d hd b b k,←mulTape_coeff φ d hd a c k]
 by_cases hk:k<2*n-3
 · simp only [dif_pos hk,Function.comp_apply,label_R,value_add φ d _ _ hd,value_neg,sub_eq_add_neg]
 · rw [dif_neg hk]
   have hz {l m : Nat} (a1 : Fin l→PT) (a2 : Fin m→PT) (h : l+m-1≤k) :
       value φ d (mulTape d a1 a2 k)=0 := by
     rw [mulTape_value φ d hd]
     apply Finset.sum_eq_zero
     intro i hi
     apply Finset.sum_eq_zero
     intro j hj
     have hne : i.val+j.val≠k := by omega
     rw [if_neg hne]
   rw [hz _ _ (by omega),hz _ _ (by omega),sub_zero]
theorem label_B_value (n:Nat)(hn:9≤n)(φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT):
 polyOf (value φ d ∘label_B n d a b c)=GammaActualLowerTerminal.P*(polyOf (value φ d ∘c))^2-
      polyOf (value φ d ∘a)*polyOf (value φ d ∘b):=by
 have hP : polyOf (value φ d ∘ (poleP : Fin 7→PT))=GammaActualLowerTerminal.P := by
    simp [polyOf,poleP,Fin.sum_univ_succ,value_const,map_ofNat,map_neg,C_neg,C_ofNat,
      GammaActualLowerTerminal.P] <;> ring
 have hC := full_mul_tape φ d hd c c
 let c2 := fun i : Fin ((n-3)+(n-3)-1)=>mulTape d c c i.val
 change polyOf (value φ d ∘ c2)=_ at hC
 rw [←hP,pow_two,←hC]
 ext k
 rw [polyOf_coeff,coeff_sub,←mulTape_coeff φ d hd a b k,←mulTape_coeff φ d hd poleP c2 k]
 by_cases hk:k<2*n-1
 · simp only [dif_pos hk,Function.comp_apply,label_B,value_add φ d _ _ hd,value_neg,sub_eq_add_neg,c2]
 · rw [dif_neg hk]
   have hz {l m : Nat} (a1 : Fin l→PT) (a2 : Fin m→PT) (h : l+m-1≤k) :
       value φ d (mulTape d a1 a2 k)=0 := by
     rw [mulTape_value φ d hd]
     apply Finset.sum_eq_zero
     intro i hi
     apply Finset.sum_eq_zero
     intro j hj
     have hne : i.val+j.val≠k := by omega
     rw [if_neg hne]
   rw [hz _ _ (by omega),hz _ _ (by omega),sub_zero]
noncomputable def label_Z0 (n:Nat)(d raw:Fin 364→A)(D:Nat→PT)(R:List PT)
 (a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT):Fin 9→PT:=
 let s:=projectInvTape d raw D R
 let t:=List.ofFn fun k:Fin ((2*n-1)+9-1)=>mulTape d (label_B n d a b c) s k.val
 initialRemainder d 9 D t
theorem label_Z0_value (n:Nat)(hn:9≤n)(φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (bD:Nat→PT)(D:K[X])(hdm:D.Monic)(hdeg:D.natDegree=9)(hD:∀ k,value φ d (bD k)=D.coeff k)
 (a:Fin (n+1)→PT)(b:Fin (n-1)→PT)(c:Fin (n-3)→PT):
 let R:=List.ofFn (label_R n d a b c)
 let s:=polyOf (value φ d ∘projectInvTape d raw bD R)
 tap φ d (label_Z0 n d raw bD R a b c)=
 ((GammaActualLowerTerminal.P*(polyOf (value φ d ∘c))^2-polyOf (value φ d ∘a)*polyOf (value φ d ∘b))*s)%ₘD:=by
 dsimp only [tap,label_Z0]
 rw [dv_tape φ d hd _ bD D hdm hdeg hD]
 have H:=full_mul_tape φ d hd (label_B n d a b c)
    (projectInvTape d raw bD (List.ofFn (label_R n d a b c)))
 change (polyOf (fun i : Fin ((2*n-1)+9-1)=>value φ d (mulTape d (label_B n d a b c) (projectInvTape d raw bD (List.ofFn (label_R n d a b c))) i.val)))%ₘD=_
 rw [H,label_B_value n hn φ d hd]
#print axioms label_R_value
#print axioms label_B_value
#print axioms label_Z0_value
end AtlasD6GenericLabelProjection