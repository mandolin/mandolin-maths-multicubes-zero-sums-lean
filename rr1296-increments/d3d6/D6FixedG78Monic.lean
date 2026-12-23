
import D6FixedG78
namespace GammaActualQuarticDMonic
open Polynomial GammaActualG7G8 GammaActualQuarticChartFixed
variable {L : Type*} [Field L] [CharZero L]
noncomputable def dLow (u : L) : L[X] :=
    C (8*u^2)+C (4*u^2+8*u+8)*X+C (2*u^2+4*u+8)*X^2+C (2*u^2+2*u)*X^3
theorem actual_D_split (u : L) : D (C u)=X^4+dLow u := by
  unfold D dLow
  simp only [map_add,map_mul,map_pow,map_ofNat,map_one]
  ring
theorem dLow_deg (u : L) : (dLow u).natDegree≤3 := by
  unfold dLow
  have H (a : L) (n : ℕ) : (C a*X^n).natDegree≤n :=
    le_trans (natDegree_mul_le ..) (by simp)
  have a : (C (8*u^2):L[X]).natDegree≤3 := by simp only [natDegree_C,Nat.zero_le]
  have b : (C (4*u^2+8*u+8)*X:L[X]).natDegree≤3 :=
    (by simpa only [pow_one] using H (4*u^2+8*u+8) 1 : _ ≤ 1).trans (by decide)
  have c := (H (2*u^2+4*u+8) 2).trans (by decide : 2≤3)
  have d := H (2*u^2+2*u) 3
  exact le_trans (natDegree_add_le ..) (max_le (le_trans (natDegree_add_le ..)
    (max_le (le_trans (natDegree_add_le ..) (max_le a b)) c)) d)
theorem D_actual_monic_degree (u : L) : (D (C u)).Monic ∧ (D (C u)).natDegree=4 := by
  rw [actual_D_split]
  refine ⟨(monic_X_pow _).add_of_left ?_,?_⟩
  · rw [degree_X_pow]
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ((dLow_deg u).trans_lt (by decide)))
  · rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow _
    · rw [natDegree_X_pow]
      exact (dLow_deg u).trans_lt (by decide)
theorem D_reflected_monic_degree (u : L) :
    (reflectX (D (C u))).Monic ∧ (reflectX (D (C u))).natDegree=4 := by
  obtain ⟨hm,hd⟩ := D_actual_monic_degree u
  have hp : ((-X):L[X]).natDegree=1 := by simp
  change ((D (C u)).comp (-X)).Monic ∧ ((D (C u)).comp (-X)).natDegree=4
  refine ⟨?_,by rw [natDegree_comp,hp,hd,mul_one]⟩
  unfold Monic
  rw [leadingCoeff_comp (by rw [hp];decide),hm,hd,leadingCoeff_neg,leadingCoeff_X]
  norm_num
theorem oldD_monic (D0 : L[X]) (hm : D0.Monic) (hd : D0.natDegree=4) : (oldD D0).Monic := by
  have h1 : (C (2:L)*X:L[X]).natDegree=1 := by simp
  unfold oldD Monic
  rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by rw [h1];decide),
    hm,hd,leadingCoeff_C_mul_X]
  norm_num
theorem oldD_degree (D0 : L[X]) (hd : D0.natDegree=4) : (oldD D0).natDegree=4 := by
  have h1 : (C (2:L)*X:L[X]).natDegree=1 := by simp
  unfold oldD
  rw [natDegree_C_mul (by norm_num : ((16:L)⁻¹)≠0),natDegree_comp,h1,hd,mul_one]
theorem actual_old_quartics_monic (u : L) (r : Bool) :
    let D0 := if r then reflectX (D (C u)) else D (C u)
    (oldD D0).Monic ∧ (oldD D0).natDegree=4 := by
  cases r
  · exact ⟨oldD_monic _ (D_actual_monic_degree u).1 (D_actual_monic_degree u).2,
      oldD_degree _ (D_actual_monic_degree u).2⟩
  · exact ⟨oldD_monic _ (D_reflected_monic_degree u).1 (D_reflected_monic_degree u).2,
      oldD_degree _ (D_reflected_monic_degree u).2⟩
#print axioms GammaActualQuarticDMonic.actual_old_quartics_monic
end GammaActualQuarticDMonic
