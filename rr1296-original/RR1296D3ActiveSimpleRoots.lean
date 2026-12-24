import RR1296D3ActiveCurvePoints
namespace RR1296D3ActiveSimpleRoots
open Multicubes Polynomial RR1296D3ActiveCurvePoints RR1296D3ActiveFiberRemainder
open RR1296D3ActualActiveRows RR1296D3QuarticJets
variable {K : Type*} [Field K] [CharZero K]
theorem active_root_nonzero (x y : Fin 4 → K) (g : Fin 4) (a : K)
    (hg : goodParams x y) (ha : (rrVariableDivisor y g).eval a=0) : a≠0 := by
  obtain ⟨_,_,hy0,hy1,_,hy3p,hy3m⟩ := hg
  intro hh
  subst a
  fin_cases g
  · exact hy0 (by simpa [rrVariableDivisor] using ha)
  · exact inv_ne_zero hy1 (by simpa [rrVariableDivisor] using ha)
  · norm_num [rrVariableDivisor] at ha
  · have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    have hm : 2-y 3≠0 := by intro h; apply hy3m; linear_combination -h
    exact div_ne_zero hm hp (by simpa [rrVariableDivisor] using ha)
theorem active_derivative_nonzero (x y : Fin 4 → K) (g : Fin 4) (a : K)
    (hg : goodParams x y) (ha : (rrVariableDivisor y g).eval a=0) :
    (rrVariableDivisor y g).derivative.eval a≠0 := by
  have hn := active_root_nonzero x y g a hg ha
  obtain ⟨hE,_,_,_,hx2,_,_⟩ := hg
  fin_cases g
  · have H : (rrVariableDivisor y (0:Fin 4)).derivative.eval a=3*a^2 := by
      simp [rrVariableDivisor,derivative_add,derivative_pow,derivative_C]
    change (rrVariableDivisor y (0:Fin 4)).derivative.eval a≠0
    rw [H]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · have H : (rrVariableDivisor y (1:Fin 4)).derivative.eval a=3*a^2 := by
      simp [rrVariableDivisor,derivative_add,derivative_pow,derivative_C]
    change (rrVariableDivisor y (1:Fin 4)).derivative.eval a≠0
    rw [H]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  · have H : (rrVariableDivisor y (2:Fin 4)).derivative.eval a=6*a^2*(a^3+y 2) := by
      simp [rrVariableDivisor,derivative_add,derivative_pow,derivative_C,derivative_mul]
      ring
    have hE2 := hE 2
    change y 2^2=4*x 2^3+1 at hE2
    change (X^6+C (2*y 2)*X^3+1:Polynomial K).eval a=0 at ha
    simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_one] at ha
    have hs : (a^3+y 2)^2=4*x 2^3 := by linear_combination ha+hE2
    have hn2 : a^3+y 2≠0 := by
      intro h
      rw [h,zero_pow (by decide : 2≠0)] at hs
      exact mul_ne_zero (by norm_num : (4:K)≠0) (pow_ne_zero _ hx2) hs.symm
    change (rrVariableDivisor y (2:Fin 4)).derivative.eval a≠0
    rw [H]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hn2
  · have H : (rrVariableDivisor y (3:Fin 4)).derivative.eval a=6*a^5 := by
      simp [rrVariableDivisor,derivative_add,derivative_pow,derivative_C]
    change (rrVariableDivisor y (3:Fin 4)).derivative.eval a≠0
    rw [H]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
theorem active_roots_nodup (x y : Fin 4 → K) (g : Fin 4) (hg : goodParams x y) :
    (rrVariableDivisor y g).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra h
  have ht : 1 < (rrVariableDivisor y g).rootMultiplicity a := by
    rw [←(rrVariableDivisor y g).count_roots]
    omega
  obtain ⟨ha,hda⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (actual_original_D_monic y g).ne_zero).mp ht
  exact active_derivative_nonzero x y g a hg ha hda
theorem actual_active_fiber_vanishing [IsAlgClosed K] (u i : K) (x y : Fin 4 → K)
    (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) (g : Fin 4) (hg : goodParams x y) :
    (∀ h < rrVariableRows g, ∑ j, rrChartEntry u i x y (rrN b) (9+g.val,h)
        ((rrMonomials (rrN b)).getD j.val (0,0)) * v j = 0) ↔
      ∀ a ∈ (rrVariableDivisor y g).roots, (activeSection x y b v g).eval a=0 := by
  rw [actual_active_four_rows_divisor_iff]
  exact dvd_iff_eval_on_distinct_roots (IsAlgClosed.splits _) (active_roots_nodup x y g hg)
    (actual_original_D_monic y g).ne_zero
#print axioms active_root_nonzero
#print axioms active_derivative_nonzero
#print axioms active_roots_nodup
#print axioms actual_active_fiber_vanishing
end RR1296D3ActiveSimpleRoots