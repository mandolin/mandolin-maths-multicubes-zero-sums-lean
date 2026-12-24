import RR1296D4AActualKnownProjection
import RR1296D3FixedSupportAvoidance
import RR1296D3FixedQuarticDisjoint
namespace RR1296D4AProjectionRootClassification
open Polynomial Multicubes RR1296D4AActualKnownProjection RR1296D3Bridge RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots RR1296D3ActiveSupportConditions RR1296D3FixedSupportAvoidance RR1296D3FixedQuarticDisjoint
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem origin_projection_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 0).eval a=0 ↔ a=0 := by
  change (X^3:K[X]).eval a=0 ↔ a=0
  simp
theorem g3_projection_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 1).eval a=0 ↔ a^6= -1 := by
  change (X^6+C (1:K)).eval a=0 ↔ _
  rw [eval_add,eval_pow,eval_X,eval_C]
  constructor <;> intro h <;> linear_combination h
theorem g4_projection_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 2).eval a=0 ↔ a^3= -i := by
  change ((X^3+C i)^2:K[X]).eval a=0 ↔ _
  rw [eval_pow,pow_eq_zero_iff (by decide),eval_add,eval_pow,eval_X,eval_C]
  constructor <;> intro h <;> linear_combination h
theorem branch_minus_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 3).eval a=0 ↔ a= -1 := by
  change (X+C (1:K)).eval a=0 ↔ _
  rw [eval_add,eval_X,eval_C]
  constructor <;> intro h <;> linear_combination h
theorem branch_quad_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 4).eval a=0 ↔ a^2+a+1=0 := by
  change (X^2+X+1:K[X]).eval a=0 ↔ _
  simp only [eval_add,eval_pow,eval_X,eval_one]
theorem branch_plus_zero (u i : K) (y : Fin 4→K) (a : K) :
    (sourceProjectionPiece u i y 7).eval a=0 ↔ a=1 := by
  change (X-C (1:K)).eval a=0 ↔ _
  rw [eval_sub,eval_X,eval_C,sub_eq_zero]
theorem quad_sixth (a : K) (h : a^2+a+1=0) : a^6=1 := RR1296D3ActualStalkFixedSingle.quadratic_sixth a h
theorem g4_sixth (i a : K) (hi : i^2= -1) (h : a^3= -i) : a^6= -1 := by
  rw [show (6:ℕ)=3*2 by decide,pow_mul,h,neg_sq,hi]
theorem quartic_root_exclusions (u a : K) (hu : u^3=2) (q : ℕ) (hq : q=6∨q=7)
    (h : (quarticD u q).eval a=0) : a≠0 ∧ a^6≠1 ∧ a^6≠ -1 := by
  have hr : a∈(quarticD u q).roots := (mem_roots (RR1296D3Quartic.actual_quartic_monic_degree u q).1.ne_zero).mpr h
  refine ⟨fun e=>quartic_avoids_zero u hu q (e▸h),quartic_avoids_branchpoints u a hu q hr,?_⟩
  rcases hq with rfl|rfl
  · exact quartic_positive_avoids_neg_sixth u a hu h
  · exact quartic_negative_avoids_neg_sixth u a hu h
theorem active_root_exclusions (x y : Fin 4→K) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hb : branchAvoid y) (g : Fin 4) (a : K) (h : (rrVariableDivisor y g).eval a=0) :
    a≠0 ∧ a^6≠1 ∧ a^6≠ -1 :=
  ⟨active_root_nonzero x y g a hg h,active_avoids_fixed_branchpoints x y hg hx0 hx1 g a h,
   active_avoids_fixed_sixth_neg_one x y hg hb g a h⟩
#print axioms g3_projection_zero
#print axioms g4_projection_zero
#print axioms quartic_root_exclusions
#print axioms active_root_exclusions
end RR1296D4AProjectionRootClassification


