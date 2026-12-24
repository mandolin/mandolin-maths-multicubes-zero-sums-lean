import D6Tag1LiteralUpperEf
import D6Tag1ActualFSource
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6Tag1ActualCRT GammaActualUpperCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def physicalW9 (d raw : Fin 364→A) (D : Fin 10→PT) (Y : Fin 9→PT) (k : Fin 9) : PT :=
  tag1WTape d raw D Y k.val
def physicalV33 (d raw : Fin 364→A) (q : A) (D : Fin 10→PT) (k : Fin 33) : PT :=
  tag1VTape d raw q D k.val
theorem realW9_poly (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y : Fin 9→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    bankPoly φ d (physicalW9 d raw D Y)=upperCorr φ raw d (bankPoly φ d D) (bankPoly φ d Y) := by
  apply bankPoly_eq_of_coeffs
  · let F := bankPoly φ d D
    have hn : F≠1 := by
      intro h
      change F.natDegree=9 at hD9
      rw [h,natDegree_one] at hD9
      omega
    have h := natDegree_modByMonic_lt (bankPoly φ d Y-bankPoly φ d (g0Bank raw)) hD hn
    rw [hD9] at h
    unfold upperCorr
    exact (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_le _ _).trans_lt h)
      ((bank_poly_deg φ d _).trans_lt (by decide : 8<9)))
  · intro i
    exact (actual_g_W_tapes φ d raw hd q D Y hD hD9 i.val).2
theorem realV33_poly (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (hD : (bankPoly φ d D).Monic)
    (hD9 : (bankPoly φ d D).natDegree=9) :
    bankPoly φ d (physicalV33 d raw q D)
      =bankPoly φ d (alphaBank raw) -(bankPoly φ d (alphaBank raw))%ₘ(bankPoly φ d D)
        +C (φ q)*bankPoly φ d (alphaTailBank raw) := by
  apply bankPoly_eq_of_coeffs
  · exact alphaV0_degree φ d raw q _ hD hD9
  · intro i
    exact actual_v_tape φ d raw hd q D hD hD9 i.val
theorem realAlphaTail_read (φ : A→+*K) (d raw : Fin 364→A) (D : Fin 10→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9) :
    (bankPoly φ d (alphaTailBank raw))%ₘ(bankPoly φ d D)=bankPoly φ d (alphaTailBank raw) := by
  apply (modByMonic_eq_self_iff hD).2
  rw [degree_eq_natDegree hD.ne_zero,hD9]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (bank_poly_deg φ d (alphaTailBank raw)).trans_lt (by decide : 8<9))
#print axioms realW9_poly
#print axioms realV33_poly
#print axioms realAlphaTail_read
end D6Tag1ActualUpperPorts

