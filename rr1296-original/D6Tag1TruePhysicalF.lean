import D6Tag1PhysicalBankUpper
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def peTag1 (k : Nat) : PT :=
  if k=1 then pConst 1 else if k=2 then pConst 45 else if k=3 then pConst 1080
  else if k=4 then pConst 14580 else if k=5 then pConst 104976 else if k=6 then pConst 314928 else pConst 0
theorem peTag1_coeff (φ : A→+*K) (d : Fin 364→A) (k : Nat) :
    value φ d (peTag1 k)=(GammaActualUpperPE.Pe (1:K)).coeff k := by
  by_cases h:k≤6
  · interval_cases k <;> simp [peTag1,GammaActualUpperPE.Pe,value_const,coeff_add,coeff_X_pow,coeff_X,map_ofNat]
  · have e1 : k≠1 := by omega
    have e2 : k≠2 := by omega
    have e3 : k≠3 := by omega
    have e4 : k≠4 := by omega
    have e5 : k≠5 := by omega
    have e6 : k≠6 := by omega
    simp [peTag1,GammaActualUpperPE.Pe,value_const,coeff_add,coeff_X_pow,coeff_X,e1,e2,e3,e4,e5,e6,
      Ne.symm e1,Ne.symm e2,Ne.symm e3,Ne.symm e4,Ne.symm e5,Ne.symm e6]
def sqBank (d : Fin 364→A) (a : Fin 12→PT) (k : Fin 23) : PT := mulTape d a a k.val
def cbBank (d : Fin 364→A) (a : Fin 12→PT) (k : Fin 34) : PT :=
  mulTape d a (sqBank d a) k.val
def fTag1Bank (d : Fin 364→A) (a : Fin 12→PT) (k : Fin 34) : PT :=
  pAdd d (cbBank d a k) (pNeg (peTag1 k.val))
theorem sqBank_eval_poly (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (a : Fin 12→PT) :
    bankPoly φ d (sqBank d a)=(bankPoly φ d a)^2 := by
  apply Polynomial.ext
  intro k
  by_cases h : k<23
  · rw [pow_two]
    unfold bankPoly
    rw [polyOf_coeff,dif_pos h]
    exact mulTape_coeff φ d hd a a k
  · have hc : ((bankPoly φ d a)^2).natDegree ≤ 22 :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (bank_poly_deg φ d a))
    rw [coeff_eq_zero_of_natDegree_lt (by omega : ((bankPoly φ d a)^2).natDegree<k)]
    unfold bankPoly
    rw [polyOf_coeff,dif_neg h]
theorem actual_fTag1_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (a : Fin 12→PT) (k : Fin 34) :
    value φ d (fTag1Bank d a k)=((bankPoly φ d a)^3-GammaActualUpperPE.Pe (1:K)).coeff k.val := by
  unfold fTag1Bank cbBank
  rw [value_add φ d _ _ hd,value_neg,peTag1_coeff,mulTape_coeff φ d hd]
  change (bankPoly φ d a*bankPoly φ d (sqBank d a )).coeff k.val+ -
    (GammaActualUpperPE.Pe (1:K)).coeff k.val=_
  rw [sqBank_eval_poly φ d hd,←pow_succ',coeff_sub,sub_eq_add_neg]
#print axioms actual_fTag1_value
end D6Tag1ActualUpperPorts



