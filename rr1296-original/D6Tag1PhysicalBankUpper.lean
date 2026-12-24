import D6Tag1PhysicalUpperTapes
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial D6FormalActualPorts D6LiteralTapes D6Tag1ActualCRT D6PhysicalActualELiteral
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def bankTape {n : Nat} (a : Fin n→PT) (k : Nat) : PT :=
  if h : k<n then a ⟨k,h⟩ else pConst 0
theorem bankTape_coeff (φ : A→+*K) (d : Fin 364→A) {n : Nat} (a : Fin n→PT) (k : Nat) :
    value φ d (bankTape a k)=(bankPoly φ d a).coeff k := by
  unfold bankTape bankPoly
  rw [polyOf_coeff]
  split_ifs <;> simp [value_const]
def tag1GTape (d raw : Fin 364→A) (q : A) (D : Fin 10→PT) (Y : Fin 9→PT) : Nat→PT :=
    pGammaG d (bankTape D) (bankTape Y) (bankTape (g0Bank raw)) (bankTape (gTailBank raw))
      (rhoBank raw) (pConst q) 3
def tag1VTape (d raw : Fin 364→A) (q : A) (D : Fin 10→PT) : Nat→PT :=
    pGammaV0 d (bankTape D) (bankTape (alphaBank raw)) (bankTape (alphaTailBank raw)) (pConst q)
def tag1WTape (d raw : Fin 364→A) (D : Fin 10→PT) (Y : Fin 9→PT) (k : Nat) : PT :=
  let c := pMonicRem d (bankTape D) 9 (fun i=>pSub d (bankTape Y i) (bankTape (g0Bank raw) i)) 3 k
  pAdd d (pMul c (etaBank raw)) (bankTape (gTailBank raw) k)
theorem actual_g_W_tapes (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (Y : Fin 9→PT) (hD : (bankPoly φ d D).Monic)
    (hD9 : (bankPoly φ d D).natDegree=9) (k : Nat) :
    value φ d (tag1GTape d raw q D Y k)=
      (upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y)).coeff k ∧
    value φ d (tag1WTape d raw D Y k)=
      (upperCorr φ raw d (bankPoly φ d D) (bankPoly φ d Y)).coeff k := by
  let P := bankPoly φ d Y-bankPoly φ d (g0Bank raw)
  have hp : P.natDegree≤11 :=
    (natDegree_sub_le _ _).trans (max_le ((bank_poly_deg φ d Y).trans (by decide)) (bank_poly_deg φ d _))
  have hp' : P.degree < ((9+3:ℕ):WithBot ℕ) :=
    P.degree_le_natDegree.trans_lt (by exact_mod_cast (show P.natDegree<12 by omega))
  constructor
  · simpa only [tag1GTape,upperG,value_const] using
      physical_gamma_g_tape φ d hd (bankTape D) (bankTape Y) (bankTape (g0Bank raw))
        (bankTape (gTailBank raw)) (rhoBank raw) (pConst q) 3 k _ _ _ _
        (bankTape_coeff φ d D) (bankTape_coeff φ d Y) (bankTape_coeff φ d _) (bankTape_coeff φ d _) hD hD9 hp'
  · have hr := physical_rem_value φ d hd (bankTape D)
        (fun i=>pSub d (bankTape Y i) (bankTape (g0Bank raw) i)) (bankPoly φ d D) P 9 3
        (bankTape_coeff φ d D) (by intro; simp [P,value_pSub φ d hd,bankTape_coeff,coeff_sub]) hD hD9 hp' k
    simp [tag1WTape,upperCorr,coeff_add,coeff_C_mul,value_add φ d _ _ hd,value_mul,hr,bankTape_coeff,P,mul_comm]
theorem actual_v_tape (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (D : Fin 10→PT) (hD : (bankPoly φ d D).Monic)
    (hD9 : (bankPoly φ d D).natDegree=9) (k : Nat) :
    value φ d (tag1VTape d raw q D k) =
      (bankPoly φ d (alphaBank raw) -(bankPoly φ d (alphaBank raw))%ₘ(bankPoly φ d D)+
        C (φ q)*bankPoly φ d (alphaTailBank raw)).coeff k := by
  have hp : (bankPoly φ d (alphaBank raw)).degree < (33:WithBot ℕ) :=
    (bankPoly φ d (alphaBank raw)).degree_le_natDegree.trans_lt (by exact_mod_cast
        ((bank_poly_deg φ d (alphaBank raw)).trans_lt (by decide : 32<33)))
  simpa only [tag1VTape,value_const] using physical_gamma_alpha_tape φ d hd
    (bankTape D) (bankTape (alphaBank raw)) (bankTape (alphaTailBank raw)) (pConst q) k
    _ _ _ (bankTape_coeff φ d D) (bankTape_coeff φ d _) (bankTape_coeff φ d _) hD hD9 hp
#print axioms actual_g_W_tapes
#print axioms actual_v_tape
end D6Tag1ActualUpperPorts


