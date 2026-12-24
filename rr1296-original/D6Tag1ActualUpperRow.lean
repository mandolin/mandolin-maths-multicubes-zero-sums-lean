import D6Tag1TruePhysicalF
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6Tag1ActualCRT GammaActualUpperRemainders
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def shiftTape {n : Nat} (p : Fin n→PT) (k : Nat) : PT :=
  match k with
  | 0 => pConst 0
  | l+1 => bankTape p l
theorem shiftTape_value (φ : A→+*K) (d : Fin 364→A) {n : Nat} (p : Fin n→PT) (k : Nat) :
    value φ d (shiftTape p k)=(X*bankPoly φ d p).coeff k := by
  cases k with
  | zero => simp [shiftTape,value_const,coeff_X_mul_zero]
  | succ k => rw [coeff_X_mul]; exact bankTape_coeff φ d p k
def vStepTag1 (d : Fin 364→A) (f : Fin 34→PT) (v : Fin 33→PT) (k : Fin 33) : PT :=
  pSub d (shiftTape v k.val) (pMul (f ⟨k.val,by omega⟩) (v 32))
def beforeEStep (d : Fin 364→A) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Nat) : PT :=
  if h : k<9 then pSub d (shiftTape e k) (pMul (Ef ⟨k,h⟩) (v 32)) else shiftTape e k
def eStepTag1 (d : Fin 364→A) (D : Fin 10→PT) (Ef : Fin 9→PT) (v : Fin 33→PT)
    (e : Fin 9→PT) (k : Fin 9) : PT :=
  pMonicRem d (bankTape D) 9 (beforeEStep d Ef v e) 1 k.val
theorem vStepTag1_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (v : Fin 33→PT) (k : Fin 33) :
    value φ d (vStepTag1 d f v k)=(row (bankPoly φ d f) (bankPoly φ d v)).coeff k.val := by
  let g := bankPoly φ d f
  let w := bankPoly φ d v
  have hf : value φ d (f ⟨k.val,by omega⟩)=g.coeff k.val := by simpa [bankTape,show k.val<34 by omega,g] using bankTape_coeff φ d f k.val
  have hv : value φ d (v 32)=w.coeff 32 := by simpa [bankTape] using bankTape_coeff φ d v 32
  rw [vStepTag1,value_pSub φ d hd,shiftTape_value,value_mul,hf,hv]
  simp [row,coeff_sub,coeff_C_mul,mul_comm,g,w]
theorem beforeEStep_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Nat) :
    value φ d (beforeEStep d Ef v e k)=
      (X*bankPoly φ d e-C ((bankPoly φ d v).coeff 32)*bankPoly φ d Ef).coeff k := by
  have hv : value φ d (v 32)=(bankPoly φ d v).coeff 32 := by simpa [bankTape] using bankTape_coeff φ d v 32
  unfold beforeEStep
  by_cases h : k<9
  · have hEf : value φ d (Ef ⟨k,h⟩)=(bankPoly φ d Ef).coeff k := by simpa [bankTape,h] using bankTape_coeff φ d Ef k
    rw [dif_pos h,value_pSub φ d hd,shiftTape_value,value_mul,hEf,hv,coeff_sub,coeff_C_mul,mul_comm ((bankPoly φ d Ef).coeff k)]
  · rw [dif_neg h,shiftTape_value,coeff_sub,coeff_C_mul]
    have hZ : (bankPoly φ d Ef).coeff k=0 :=
      coeff_eq_zero_of_natDegree_lt (by have hh := bank_poly_deg φ d Ef; omega)
    simp [hZ]
theorem eStepTag1_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Fin 9)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    value φ d (eStepTag1 d D Ef v e k) =
      (error (bankPoly φ d D) (bankPoly φ d Ef) (bankPoly φ d v) (bankPoly φ d e)).coeff k.val := by
  let P := X*bankPoly φ d e-C ((bankPoly φ d v).coeff 32)*bankPoly φ d Ef
  have hP : P.natDegree≤9 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le).trans ((Nat.add_le_add natDegree_X_le (bank_poly_deg φ d e))))
      ((natDegree_C_mul_le _ _).trans ((bank_poly_deg φ d Ef).trans (by decide))))
  have hp : P.degree < ((9+1:Nat):WithBot Nat) :=
    P.degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree<10 by omega))
  exact physical_rem_value φ d hd (bankTape D) (beforeEStep d Ef v e) _ P 9 1
    (bankTape_coeff φ d D) (beforeEStep_value φ d hd Ef v e) hD hD9 hp k.val
#print axioms vStepTag1_value
#print axioms eStepTag1_value
end D6Tag1ActualUpperPorts



