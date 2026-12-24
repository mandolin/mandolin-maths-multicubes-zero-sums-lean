import D6Tag1ActualMatrixBanks
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def physicalG12 (d raw : Fin 364→A) (q : A) (D : Fin 10→PT) (Y : Fin 9→PT) (k : Fin 12) : PT :=
  tag1GTape d raw q D Y k.val
theorem realG12_poly (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    bankPoly φ d (physicalG12 d raw q D Y)=upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y) := by
  have e := actual_g_monic_bank φ raw d q (bankPoly φ d D) (bankPoly φ d Y) hD hD9
  apply bankPoly_eq_of_coeffs _ _ _ _ (e.natDegree_eq.trans_lt (by decide))
  intro i
  exact (actual_g_W_tapes φ d raw hd q D Y hD hD9 i.val).1
theorem physical_fBank_poly (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (g : Fin 12→PT) :
    bankPoly φ d (fTag1Bank d g)=(bankPoly φ d g)^3-GammaActualUpperPE.Pe (1:K) := by
  have hc : ((bankPoly φ d g)^3).natDegree≤33 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (bank_poly_deg φ d g))
  have hf := natDegree_sub_le_of_le hc ((Pe_deg_cap (1:K)).trans (by decide : 6≤33))
  exact bankPoly_eq_of_coeffs _ _ _ _ (hf.trans_lt (by decide)) (actual_fTag1_value φ d hd g)
theorem realTag1_f33 (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    IsMonicOfDegree (bankPoly φ d (fTag1Bank d (physicalG12 d raw q D Y))) 33 := by
  rw [physical_fBank_poly φ d hd,realG12_poly φ d raw hd q D Y hD hD9]
  exact actual_f_monic_bank _ (actual_g_monic_bank φ raw d q _ _ hD hD9) 1
#print axioms realG12_poly
#print axioms realTag1_f33
end D6Tag1ActualUpperPorts

