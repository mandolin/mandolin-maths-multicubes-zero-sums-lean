import D6Tag1UpperBankDegree
set_option linter.all false
namespace D6Tag1ActualCRT
open Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ProjectionClosure D6PhysicalActualELiteral
open GammaUpperProductionCore GammaActualUpperJoined GammaActualUpperFinalChain GammaActualUpperCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def upperG (φ : A→+*K) (raw d : Fin 364→A) (q : A) (D Y : K[X]) : K[X] :=
  let G0 := bankPoly φ d (g0Bank raw)
  G0+(C (value φ d (rhoBank raw))*((Y-G0)%ₘ D)+C (φ q)*bankPoly φ d (gTailBank raw))
noncomputable def upperCorr (φ : A→+*K) (raw d : Fin 364→A) (D Y : K[X]) : K[X] :=
  C (value φ d (etaBank raw))*((Y-bankPoly φ d (g0Bank raw))%ₘ D)+bankPoly φ d (gTailBank raw)
theorem upperG_hG (φ : A→+*K) (raw d : Fin 364→A) (q : A) (D Y : K[X])
    (hd : φ (d 274)≠0) (he : d 274=ctrEta raw+ctrXi raw*q) :
    mk D (upperG φ raw d q D Y)=mk D Y+of D (φ q)*mk D (upperCorr φ raw d D Y) := by
  simpa only [upperG,upperCorr,rho_274_value,eta_274_value,ctrEta,ctrXi] using
    actualTag1_crt_hG φ raw d q hd he D Y (bankPoly φ d (g0Bank raw)) (bankPoly φ d (gTailBank raw))
theorem alphaV0_degree (φ : A→+*K) (d raw : Fin 364→A) (q : A) (D : K[X])
    (hD : D.Monic) (hD9 : D.natDegree=9) :
    (bankPoly φ d (alphaBank raw) - (bankPoly φ d (alphaBank raw))%ₘ D +
      C (φ q)*bankPoly φ d (alphaTailBank raw)).natDegree<33 := by
  let P := bankPoly φ d (alphaBank raw)
  let T := bankPoly φ d (alphaTailBank raw)
  have hp : P.natDegree≤32 := bank_poly_deg φ d (alphaBank raw)
  have ht : T.natDegree≤8 := bank_poly_deg φ d (alphaTailBank raw)
  have hr : (P%ₘ D).natDegree≤8 := by
    have e := degree_modByMonic_lt P hD
    rw [degree_eq_natDegree hD.ne_zero,hD9] at e
    apply natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    exact coeff_eq_zero_of_degree_lt (e.trans_le (by exact_mod_cast (show 9≤n by omega)))
  have hp' : (P-P%ₘ D).natDegree≤32 := (natDegree_sub_le _ _).trans (max_le hp (hr.trans (by decide)))
  exact (natDegree_add_le _ _).trans_lt (max_lt (hp'.trans_lt (by decide))
    ((natDegree_C_mul_le _ _).trans_lt (ht.trans_lt (by decide))))
#print axioms upperG_hG
#print axioms alphaV0_degree
end D6Tag1ActualCRT

