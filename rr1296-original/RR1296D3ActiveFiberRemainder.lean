import RR1296D3BlockExhaustion
import RR1296D3Tag1Project
import Mathlib.Algebra.Polynomial.RingDivision
namespace RR1296D3ActiveFiberRemainder
open Multicubes Polynomial Matrix
open RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K]
noncomputable def activeSection (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) : Polynomial K :=
  ∑ j, v j • (X^(pickedMonomial b j).1 * (rrVariableZ x y g)^(pickedMonomial b j).2)
theorem original_active_divisor_degree (y : Fin 4 → K) (g : Fin 4) :
    (rrVariableDivisor y g).natDegree=rrVariableRows g := by
  fin_cases g
  · simp [rrVariableDivisor,rrVariableRows,natDegree_X_pow_add_C]
  · simp [rrVariableDivisor,rrVariableRows,natDegree_X_pow_add_C]
  · simp only [rrVariableDivisor,rrVariableRows,Fin.isValue,Fin.val_mk]
    norm_num
    have h : (C (2*y 2) * X^3 : Polynomial K).natDegree ≤ 3 :=
      natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X_pow,zero_add,le_refl])
    have H : (X^6 + C (2*y 2) * X^3 : Polynomial K).natDegree=6 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using (lt_of_le_of_lt h (by decide : 3<6))),natDegree_X_pow]
    rw [←map_mul]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [H,natDegree_one]; decide),H]
  · simp [rrVariableDivisor,rrVariableRows,natDegree_X_pow_add_C]
theorem active_section_row (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (h : Nat) :
    (∑ j, rrChartEntry u i x y (rrN b) (9+g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j) =
      ((activeSection x y b v g) %ₘ rrVariableDivisor y g).coeff h := by
  classical
  have hg : ¬ 9+g.val<9 := by omega
  have hg' : 9+g.val-9<4 := by omega
  have he : (⟨9+g.val-9,hg'⟩ : Fin 4)=g := by apply Fin.ext; simp
  unfold activeSection
  change _ = ((Polynomial.modByMonicHom (rrVariableDivisor y g)) (∑ j, v j • (X^(pickedMonomial b j).1 * (rrVariableZ x y g)^(pickedMonomial b j).2))).coeff h
  rw [map_sum]
  simp only [map_smul,Polynomial.modByMonicHom_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [rrChartEntry,hg,dif_neg,hg',dif_pos,he,rrVariableJet,pickedMonomial,dite_false]
  ring
theorem actual_active_four_rows_divisor_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) :
    (∀ h < rrVariableRows g, ∑ j, rrChartEntry u i x y (rrN b) (9+g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j = 0) ↔
      rrVariableDivisor y g ∣ activeSection x y b v g := by
  simp_rw [active_section_row]
  exact coeffs_modByMonic_iff_dvd (RR1296D3ActualActiveRows.actual_original_D_monic y g)
    (original_active_divisor_degree y g)
#print axioms original_active_divisor_degree
#print axioms active_section_row
#print axioms actual_active_four_rows_divisor_iff
end RR1296D3ActiveFiberRemainder