import RR1296D4AProjectionProduct
import RR1296D3ActualFiberCardinality
namespace RR1296D4AActualKnownProjection
open Polynomial Multicubes RR1296D3Bridge RR1296D3Quartic RR1296D3ActiveCurvePoints RR1296D3ActiveFiberRemainder RR1296D3ActualSupportMass RR1296D3ActualActiveRows
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def sourceProjectionPiece (u i : K) (y : Fin 4→K) : Fin 12 → K[X] :=
  ![X^3,X^6+C 1,(X^3+C i)^2,X+C 1,X^2+X+1,quarticD u 6,quarticD u 7,X-C 1,
  rrVariableDivisor y 0,rrVariableDivisor y 1,rrVariableDivisor y 2,rrVariableDivisor y 3]
def sourceProjectionExponent (b : RRLabel) : Fin 12→ℕ :=
  ![(b.1 0).val,(b.1 2).val,(b.1 3).val,(b.2 0).val,(b.2 1).val,qOrder b 6,qOrder b 7,rrL b,1,1,1,1]
def sourceProjectionDegree : Fin 12→ℕ := ![3,6,6,1,2,4,4,1,3,3,6,6]
noncomputable def sourceKnownProjection (u i : K) (y : Fin 4→K) (b : RRLabel) : K[X] :=
  ∏ j : Fin 12, (sourceProjectionPiece u i y j)^(sourceProjectionExponent b j)
theorem quadratic_projection_degree : (X^2+X+1:K[X]).natDegree=2 := by
  have H : (X^2+X:K[X]).natDegree=2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [natDegree_X,natDegree_X_pow]; decide
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact H
  · rw [H,natDegree_one]; decide
theorem quadratic_projection_monic : (X^2+X+1:K[X]).Monic := by
  change (X^2+X+1:K[X]).coeff (X^2+X+1:K[X]).natDegree=1
  rw [quadratic_projection_degree]
  norm_num [coeff_add,coeff_X_pow,coeff_X,coeff_one]
theorem source_piece_monic (u i : K) (y : Fin 4→K) (j : Fin 12) : (sourceProjectionPiece u i y j).Monic := by
  fin_cases j
  · exact monic_X_pow _
  · exact monic_X_pow_add_C _ (by decide)
  · exact (monic_X_pow_add_C _ (by decide : 3≠0)).pow _
  · exact monic_X_add_C _
  · exact quadratic_projection_monic
  · exact (actual_quartic_monic_degree u 6).1
  · exact (actual_quartic_monic_degree u 7).1
  · exact monic_X_sub_C _
  · exact actual_original_D_monic y 0
  · exact actual_original_D_monic y 1
  · exact actual_original_D_monic y 2
  · exact actual_original_D_monic y 3
theorem source_piece_degree (u i : K) (y : Fin 4→K) (j : Fin 12) :
    (sourceProjectionPiece u i y j).natDegree=sourceProjectionDegree j := by
  fin_cases j
  · exact natDegree_X_pow _
  · exact natDegree_X_pow_add_C
  · change ((X^3+C i)^2 : K[X]).natDegree=6
    rw [natDegree_pow,natDegree_X_pow_add_C]
  · exact natDegree_X_add_C _
  · exact quadratic_projection_degree
  · exact (actual_quartic_monic_degree u 6).2
  · exact (actual_quartic_monic_degree u 7).2
  · exact natDegree_X_sub_C _
  · exact original_active_divisor_degree y 0
  · exact original_active_divisor_degree y 1
  · exact original_active_divisor_degree y 2
  · exact original_active_divisor_degree y 3
theorem source_known_projection_monic (u i : K) (y : Fin 4→K) (b : RRLabel) :
    (sourceKnownProjection u i y b).Monic := by
  apply monic_prod_of_monic
  intro j _
  exact (source_piece_monic u i y j).pow _
theorem source_known_projection_degree (u i : K) (y : Fin 4→K) (b : RRLabel) :
    (sourceKnownProjection u i y b).natDegree+3*(b.1 1).val=3*rrN b-9 := by
  unfold sourceKnownProjection
  rw [natDegree_prod_of_monic (s:=Finset.univ) (f:=fun j : Fin 12 => (sourceProjectionPiece u i y j)^(sourceProjectionExponent b j)) (by intro j _; exact (source_piece_monic u i y j).pow _)]
  simp_rw [natDegree_pow,source_piece_degree]
  have H : rrWeight b+rrL b+18=3*rrN b-9 := by
    have hb : 9+rrWeight b≤3*rrH b := by unfold rrH; omega
    unfold rrL rrN
    unfold rrH at hb ⊢
    omega
  rw [← H]
  simp [Fin.sum_univ_succ,sourceProjectionExponent,sourceProjectionDegree,rrWeight,qOrder]
  omega
#print axioms source_piece_monic
#print axioms source_piece_degree
#print axioms source_known_projection_degree
end RR1296D4AActualKnownProjection



