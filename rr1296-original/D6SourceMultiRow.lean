import D6SourceMultiF
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts GammaActualUpperRemainders
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def generalBankTape {n:Nat}(p:Fin n→PT)(k:Nat):PT:=if h:k<n then p ⟨k,h⟩ else pConst 0
theorem generalBankTape_coeff (φ:A→+*K)(d:I→A){n:Nat}(p:Fin n→PT)(k:Nat):
 value φ d (generalBankTape p k)=(crtTapePoly φ d p).coeff k:=by
 by_cases h:k<n <;> simp [generalBankTape,h,crtTapePoly,polyOf_coeff,value_const]
theorem general_bank_poly_deg (φ:A→+*K)(d:I→A){n:Nat}(p:Fin (n+1)→PT):
 (crtTapePoly φ d p).natDegree≤n:=by
 apply natDegree_le_iff_coeff_eq_zero.2
 intro k hk
 unfold crtTapePoly
 rw [polyOf_coeff,dif_neg (by omega)]
def generalShiftTape {n : Nat} (p : Fin n→PT) (k : Nat) : PT :=
  match k with
  | 0 => pConst 0
  | l+1 => generalBankTape p l
theorem generalShiftTape_value (φ : A→+*K) (d : I→A) {n : Nat} (p : Fin n→PT) (k : Nat) :
    value φ d (generalShiftTape p k)=(X*crtTapePoly φ d p).coeff k := by
  cases k with
  | zero => simp [generalShiftTape,value_const,coeff_X_mul_zero]
  | succ k => rw [coeff_X_mul]; exact generalBankTape_coeff φ d p k
def generalVStep (d : I→A) (f : Fin 34→PT) (v : Fin 33→PT) (k : Fin 33) : PT :=
  pSub d (generalShiftTape v k.val) (pMul (f ⟨k.val,by omega⟩) (v 32))
def generalBeforeEStep (d : I→A) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Nat) : PT :=
  if h : k<9 then pSub d (generalShiftTape e k) (pMul (Ef ⟨k,h⟩) (v 32)) else generalShiftTape e k
def generalEStep (d : I→A) (D : Fin 10→PT) (Ef : Fin 9→PT) (v : Fin 33→PT)
    (e : Fin 9→PT) (k : Fin 9) : PT :=
  pMonicRem d (generalBankTape D) 9 (generalBeforeEStep d Ef v e) 1 k.val
theorem generalVStep_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (f : Fin 34→PT) (v : Fin 33→PT) (k : Fin 33) :
    value φ d (generalVStep d f v k)=(row (crtTapePoly φ d f) (crtTapePoly φ d v)).coeff k.val := by
  let g := crtTapePoly φ d f
  let w := crtTapePoly φ d v
  have hf : value φ d (f ⟨k.val,by omega⟩)=g.coeff k.val := by simpa [generalBankTape,show k.val<34 by omega,g] using generalBankTape_coeff φ d f k.val
  have hv : value φ d (v 32)=w.coeff 32 := by simpa [generalBankTape] using generalBankTape_coeff φ d v 32
  rw [generalVStep,value_pSub φ d hd,generalShiftTape_value,value_mul,hf,hv]
  simp [row,coeff_sub,coeff_C_mul,mul_comm,g,w]
theorem generalBeforeEStep_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Nat) :
    value φ d (generalBeforeEStep d Ef v e k)=
      (X*crtTapePoly φ d e-C ((crtTapePoly φ d v).coeff 32)*crtTapePoly φ d Ef).coeff k := by
  have hv : value φ d (v 32)=(crtTapePoly φ d v).coeff 32 := by simpa [generalBankTape] using generalBankTape_coeff φ d v 32
  unfold generalBeforeEStep
  by_cases h : k<9
  · have hEf : value φ d (Ef ⟨k,h⟩)=(crtTapePoly φ d Ef).coeff k := by simpa [generalBankTape,h] using generalBankTape_coeff φ d Ef k
    rw [dif_pos h,value_pSub φ d hd,generalShiftTape_value,value_mul,hEf,hv,coeff_sub,coeff_C_mul,mul_comm ((crtTapePoly φ d Ef).coeff k)]
  · rw [dif_neg h,generalShiftTape_value,coeff_sub,coeff_C_mul]
    have hZ : (crtTapePoly φ d Ef).coeff k=0 :=
      coeff_eq_zero_of_natDegree_lt (by have hh := general_bank_poly_deg φ d Ef; omega)
    simp [hZ]
theorem generalEStep_value (φ : A→+*K) (d : I→A) (hd : ∀i,φ (d i)≠0)
    (D : Fin 10→PT) (Ef : Fin 9→PT) (v : Fin 33→PT) (e : Fin 9→PT) (k : Fin 9)
    (hD : (crtTapePoly φ d D).Monic) (hD9 : (crtTapePoly φ d D).natDegree=9) :
    value φ d (generalEStep d D Ef v e k) =
      (error (crtTapePoly φ d D) (crtTapePoly φ d Ef) (crtTapePoly φ d v) (crtTapePoly φ d e)).coeff k.val := by
  let P := X*crtTapePoly φ d e-C ((crtTapePoly φ d v).coeff 32)*crtTapePoly φ d Ef
  have hP : P.natDegree≤9 :=
    (natDegree_sub_le _ _).trans (max_le
      ((natDegree_mul_le).trans ((Nat.add_le_add natDegree_X_le (general_bank_poly_deg φ d e))))
      ((natDegree_C_mul_le _ _).trans ((general_bank_poly_deg φ d Ef).trans (by decide))))
  have hp : P.degree < ((9+1:Nat):WithBot Nat) :=
    P.degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree<10 by omega))
  exact physical_rem_value φ d hd (generalBankTape D) (generalBeforeEStep d Ef v e) _ P 9 1
    (generalBankTape_coeff φ d D) (generalBeforeEStep_value φ d hd Ef v e) hD hD9 hp k.val
#print axioms generalVStep_value
#print axioms generalEStep_value
end AtlasD6SourceMultiCRT




