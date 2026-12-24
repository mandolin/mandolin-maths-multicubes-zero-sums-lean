import D6Tag1UpperBank
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
set_option linter.all false
namespace D6Tag1ActualCRT
open Polynomial D6FormalActualPorts D6LiteralTapes
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def bankPoly (φ : A→+*K) (d : Fin 364→A) {n : Nat} (t : Fin n→PT) : K[X] :=
  polyOf (value φ d ∘ t)
theorem bank_poly_deg (φ : A→+*K) (d : Fin 364→A) {n : Nat} (t : Fin (n+1)→PT) :
    (bankPoly φ d t).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro k hk
  unfold bankPoly
  rw [polyOf_coeff,dif_neg (by omega)]
theorem g0_monic_bank (φ : A→+*K) (raw d : Fin 364→A) :
    IsMonicOfDegree (bankPoly φ d (g0Bank raw)) 11 := by
  rw [isMonicOfDegree_iff]
  refine ⟨bank_poly_deg φ d _,?_⟩
  unfold bankPoly
  rw [polyOf_coeff,dif_pos (by decide : 11<12)]
  exact by simp [g0Bank,value_const]
theorem actual_g_monic_bank (φ : A→+*K) (raw d : Fin 364→A) (q : A) (D Y : K[X])
    (hD : D.Monic) (hD9 : D.natDegree=9) :
    IsMonicOfDegree
      (bankPoly φ d (g0Bank raw)+(C (value φ d (rhoBank raw))*((Y-bankPoly φ d (g0Bank raw))%ₘ D)+
        C (φ q)*bankPoly φ d (gTailBank raw))) 11 := by
  have hR : ((Y-bankPoly φ d (g0Bank raw))%ₘ D).natDegree ≤ 8 := by
    have he := degree_modByMonic_lt (Y-bankPoly φ d (g0Bank raw)) hD
    rw [degree_eq_natDegree hD.ne_zero,hD9] at he
    apply natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    exact coeff_eq_zero_of_degree_lt (he.trans_le (by exact_mod_cast (show 9≤n by omega)))
  exact (g0_monic_bank φ raw d).add_right <| (natDegree_add_le _ _).trans_lt
    (max_lt ((natDegree_C_mul_le _ _).trans_lt (hR.trans_lt (by decide)))
            ((natDegree_C_mul_le _ _).trans_lt ((bank_poly_deg φ d _).trans_lt (by decide))))
theorem Pe_deg_cap (eps : K) : (GammaActualUpperPE.Pe eps).natDegree ≤ 6 := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro n hn
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have h5 : n ≠ 5 := by omega
  have h6 : n ≠ 6 := by omega
  simp only [GammaActualUpperPE.Pe,coeff_add,coeff_C_mul,coeff_X,coeff_X_pow,h1,h2,h3,h4,h5,h6,
    Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm h6,if_false,mul_zero,add_zero]
theorem actual_f_monic_bank (g : K[X]) (hG : IsMonicOfDegree g 11) (eps : K) :
    IsMonicOfDegree (g^3-GammaActualUpperPE.Pe eps) 33 :=
  (hG.pow 3).sub ((Pe_deg_cap eps).trans_lt (by decide))
#print axioms actual_g_monic_bank
#print axioms actual_f_monic_bank
end D6Tag1ActualCRT


