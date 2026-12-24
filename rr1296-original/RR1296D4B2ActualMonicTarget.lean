import RR1296D4B2ActualTargetInterpolation
namespace RR1296D4B2ActualMonicTarget
open Polynomial RR1296D4B2ActualTargetInterpolation
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem smallLinear_degree (A B : K) : (C A*X+C B:K[X]).natDegree≤1 := by
  have hA : (C A*X:K[X]).natDegree≤1 := by
    apply natDegree_mul_le.trans
    simp
  have hB : (C B:K[X]).natDegree≤1 := by simp
  exact (natDegree_add_le _ _).trans (max_le hA hB)
theorem prescribedMonic_monic_degree (t y d : K) : (prescribedMonic t y d).Monic ∧ (prescribedMonic t y d).natDegree=11 := by
  let R : K[X] := C (d-11*t^10)*X+C (y-t^11-(d-11*t^10)*t)
  have hR : R.natDegree≤1 := smallLinear_degree _ _
  have E : prescribedMonic t y d=X^11+R := by unfold prescribedMonic R; rw [add_assoc]
  have hlt : R.natDegree < (X^11:K[X]).natDegree := by rw [natDegree_X_pow]; omega
  have hdd : R.degree < (X^11:K[X]).degree := by
    rw [degree_X_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show R.natDegree<11 by omega))
  rw [E]
  exact ⟨(monic_X_pow 11).add_of_left hdd,by rw [natDegree_add_eq_left_of_natDegree_lt hlt,natDegree_X_pow]⟩
theorem actual_monic_good_target_root (K : Type*) [Field K] [NeZero (2:K)] [NeZero (3:K)]
    (t y : K) (hy : y^3=(targetP : K[X]).eval t) : ∃ g : K[X],
      g.Monic ∧ g.natDegree=11 ∧ g.eval t=y ∧ (g^3-targetP).eval t=0 ∧ (g^3-targetP).derivative.eval t≠0 := by
  obtain ⟨d,hd⟩ := prescribed_good_root K t y hy
  let g := prescribedMonic t y d
  have H := prescribedMonic_monic_degree t y d
  refine ⟨g,H.1,H.2,prescribedMonic_eval t y d,?_,?_⟩
  · simp [g,hy,prescribedMonic_eval]
  · unfold g
    rw [derivative_sub,derivative_pow,targetP_derivative]
    simp only [eval_sub,eval_mul,eval_pow,eval_ofNat,eval_add,eval_one,eval_X,prescribedMonic_eval,prescribedMonic_derivative]
    simpa [eval_C] using sub_ne_zero.mpr hd
#print axioms prescribedMonic_monic_degree
#print axioms actual_monic_good_target_root
end RR1296D4B2ActualMonicTarget
