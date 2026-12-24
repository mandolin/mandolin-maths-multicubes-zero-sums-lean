import RR1296D3ActualFiberMaps
namespace RR1296D3ActualFiberInverse
open Multicubes Polynomial RR1296D3ActiveCurvePoints RR1296D3ActiveSupportConditions
open RR1296D3ActualFiberMaps
variable {K : Type*} [Field K] [CharZero K]
theorem actual_fibers_backward (x y : Fin 4 → K) (g : Fin 4) (s z : K)
    (hg : goodParams x y) (hs : s≠0) (hz : z≠0)
    (hc : 4*z^3=s^6-1) (hx : mapX g s z=x g) (hy : mapY g s z= -y g) :
    (rrVariableDivisor y g).eval s=0 ∧ (rrVariableZ x y g).eval s=z := by
  obtain ⟨_,_,_,hy1,hx2,hy3p,hy3m⟩ := hg
  fin_cases g
  · change z=x 0 at hx
    change s^3= -y 0 at hy
    constructor
    · change (X^3+C (y 0):Polynomial K).eval s=0
      simp only [eval_add,eval_pow,eval_X,eval_C]
      linear_combination hy
    · change (C (x 0):Polynomial K).eval s=z
      simpa using hx.symm
  · change -z/s^2=x 1 at hx
    change (s^3)⁻¹= -y 1 at hy
    constructor
    · change (X^3+C ((y 1)⁻¹):Polynomial K).eval s=0
      simp only [eval_add,eval_pow,eval_X,eval_C]
      have E := congrArg (fun t : K => t⁻¹) hy
      simp only [inv_inv,inv_neg] at E
      linear_combination E
    · change (C (-x 1)*X^2:Polynomial K).eval s=z
      simp only [eval_mul,eval_C,eval_pow,eval_X]
      field_simp [hs] at hx
      linear_combination hx
  · change (z/s)^2=x 2 at hx
    change (s^3+(s^3)⁻¹)/2= -y 2 at hy
    have ha : (rrVariableDivisor y (2:Fin 4)).eval s=0 := by
      change (X^6+C (2*y 2)*X^3+1:Polynomial K).eval s=0
      simp only [eval_add,eval_pow,eval_X,eval_mul,eval_C,eval_one]
      field_simp [hs] at hy
      linear_combination hy
    refine ⟨ha,?_⟩
    change (rrVariableZ x y (2:Fin 4)).eval s=z
    have ht := actual_z2_times_s2 x y s hx2 ha
    field_simp [hs] at hx
    have H : z*s^2*x 2=(s^6-1)/4 := by linear_combination -z*hx+hc/4
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) hx2)
    linear_combination ht-H
  · change (s/z)^2=x 3 at hx
    change (s^6+1)/(2*z^3)= -y 3 at hy
    have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    have hm : 2-y 3≠0 := by intro h; apply hy3m; linear_combination -h
    have ha : (rrVariableDivisor y (3:Fin 4)).eval s=0 := by
      change (X^6+C (delta y):Polynomial K).eval s=0
      simp only [eval_add,eval_pow,eval_X,eval_C]
      unfold delta
      field_simp [hp]
      field_simp [hz] at hy
      linear_combination 2*hy-y 3*hc
    refine ⟨ha,?_⟩
    change (rrVariableZ x y (3:Fin 4)).eval s=z
    have ht := actual_z3_times_s2 x y s hp hm ha
    field_simp [hz] at hx
    have H : z*s^2=x 3*(s^6-1)/4 := by linear_combination z*hx+x 3*hc/4
    apply mul_right_cancel₀ (pow_ne_zero 2 hs)
    linear_combination ht-H

theorem actual_fibers_iff (x y : Fin 4 → K) (g : Fin 4) (s z : K)
    (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
    ((rrVariableDivisor y g).eval s=0 ∧ (rrVariableZ x y g).eval s=z) ↔
      (s≠0 ∧ z≠0 ∧ 4*z^3=s^6-1 ∧ mapX g s z=x g ∧ mapY g s z= -y g) := by
  constructor
  · rintro ⟨ha,rfl⟩
    exact ⟨RR1296D3ActiveSimpleRoots.active_root_nonzero x y g s hg ha,
      actual_active_Z_nonzero x y hg hx0 hx1 g s ha,
      active_root_formula x y g s hg ha,
      (actual_fibers_forward x y g s hg hx0 hx1 ha).1,
      (actual_fibers_forward x y g s hg hx0 hx1 ha).2⟩
  · rintro ⟨hs,hz,hc,hx,hy⟩
    exact actual_fibers_backward x y g s z hg hs hz hc hx hy
#print axioms actual_fibers_backward
#print axioms actual_fibers_iff
end RR1296D3ActualFiberInverse