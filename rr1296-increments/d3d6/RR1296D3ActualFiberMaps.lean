import RR1296D3FullIndependentSupport
namespace RR1296D3ActualFiberMaps
open D3Isolated Polynomial RR1296D3ZRest RR1296D3ActiveCurvePoints
open RR1296D3ActiveSimpleRoots RR1296D3ActiveSupportConditions
variable {K : Type*} [Field K] [CharZero K]
def mapX (g : Fin 4) (s z : K) : K :=
  if g=0 then z else if g=1 then -z/s^2 else if g=2 then (z/s)^2 else (s/z)^2
def mapY (g : Fin 4) (s z : K) : K :=
  if g=0 then s^3 else if g=1 then (s^3)⁻¹
  else if g=2 then (s^3+(s^3)⁻¹)/2 else (s^6+1)/(2*z^3)

theorem actual_z2_times_s2 (x y : Fin 4 → K) (s : K) (hx : x 2≠0)
    (ha : (rrVariableDivisor y (2:Fin 4)).eval s=0) :
    (rrVariableZ x y (2:Fin 4)).eval s * s^2*x 2=(s^6-1)/4 := by
  change (X^6+C (2*y 2)*X^3+1:Polynomial K).eval s=0 at ha
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one] at ha
  rw [original_z2_reduced]
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  field_simp [hx]
  linear_combination ha

theorem actual_z3_times_s2 (x y : Fin 4 → K) (s : K)
    (hp : 2+y 3≠0) (hm : 2-y 3≠0)
    (ha : (rrVariableDivisor y (3:Fin 4)).eval s=0) :
    (rrVariableZ x y (3:Fin 4)).eval s*s^2=x 3*(s^6-1)/4 := by
  let d : K := (2-y 3)/(2+y 3)
  have hd : d≠0 := div_ne_zero hm hp
  change (X^6+C d:Polynomial K).eval s=0 at ha
  simp only [eval_add,eval_pow,eval_X,eval_C] at ha
  rw [original_z3_reduced]
  change (C (-(-(x 3)*d⁻¹/4)*(1+d))*X^4 : Polynomial K).eval s * s^2 = _
  simp only [eval_mul,eval_C,eval_pow,eval_X]
  have E : s^6= -d := eq_neg_of_add_eq_zero_left ha
  calc
    _ = x 3*(1+d)*(d⁻¹*s^6)/4 := by ring
    _ = _ := by rw [E,mul_neg,inv_mul_cancel₀ hd]; ring

theorem actual_fibers_forward (x y : Fin 4 → K) (g : Fin 4) (s : K)
    (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (ha : (rrVariableDivisor y g).eval s=0) :
    mapX g s ((rrVariableZ x y g).eval s)=x g ∧
    mapY g s ((rrVariableZ x y g).eval s)= -y g := by
  let z := (rrVariableZ x y g).eval s
  have hs := active_root_nonzero x y g s hg ha
  have hz := actual_active_Z_nonzero x y hg hx0 hx1 g s ha
  have hc := active_root_formula x y g s hg ha
  obtain ⟨_,_,_,hy1,hx2,hy3p,hy3m⟩ := hg
  fin_cases g
  · change (X^3+C (y 0):Polynomial K).eval s=0 at ha
    simp only [eval_add,eval_pow,eval_X,eval_C] at ha
    constructor
    · change (C (x 0):Polynomial K).eval s=x 0
      simp
    · change s^3= -y 0
      exact eq_neg_of_add_eq_zero_left ha
  · change (X^3+C ((y 1)⁻¹):Polynomial K).eval s=0 at ha
    simp only [eval_add,eval_pow,eval_X,eval_C] at ha
    constructor
    · change -((C (-x 1)*X^2:Polynomial K).eval s)/s^2=x 1
      simp only [eval_mul,eval_C,eval_pow,eval_X]
      field_simp [hs]
    · change (s^3)⁻¹= -y 1
      rw [eq_neg_of_add_eq_zero_left ha,inv_neg,inv_inv]
  · change (X^6+C (2*y 2)*X^3+1:Polynomial K).eval s=0 at ha
    have ht := actual_z2_times_s2 x y s hx2 ha
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one] at ha
    change 4*((rrVariableZ x y (2:Fin 4)).eval s)^3=s^6-1 at hc
    change (rrVariableZ x y (2:Fin 4)).eval s≠0 at hz
    constructor
    · change (((rrVariableZ x y (2:Fin 4)).eval s)/s)^2=x 2
      have H : (rrVariableZ x y (2:Fin 4)).eval s * s^2*x 2 =
          ((rrVariableZ x y (2:Fin 4)).eval s)^3 := by linear_combination ht-hc/4
      have HH : s^2*x 2=((rrVariableZ x y (2:Fin 4)).eval s)^2 := by
        apply mul_left_cancel₀ hz
        linear_combination H
      field_simp [hs]
      linear_combination -HH
    · change (s^3+(s^3)⁻¹)/2= -y 2
      field_simp [hs]
      linear_combination ha
  · have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    have hm : 2-y 3≠0 := by intro h; apply hy3m; linear_combination -h
    have ht := actual_z3_times_s2 x y s hp hm ha
    change (X^6+C (delta y):Polynomial K).eval s=0 at ha
    simp only [eval_add,eval_pow,eval_X,eval_C] at ha
    change 4*((rrVariableZ x y (3:Fin 4)).eval s)^3=s^6-1 at hc
    change (rrVariableZ x y (3:Fin 4)).eval s≠0 at hz
    constructor
    · change (s/(rrVariableZ x y (3:Fin 4)).eval s)^2=x 3
      have H : (rrVariableZ x y (3:Fin 4)).eval s * s^2 =
          x 3*((rrVariableZ x y (3:Fin 4)).eval s)^3 := by linear_combination ht-x 3*hc/4
      have HH : s^2=x 3*((rrVariableZ x y (3:Fin 4)).eval s)^2 := by
        apply mul_left_cancel₀ hz
        linear_combination H
      field_simp [hz]
      simpa [mul_comm] using HH
    · change (s^6+1)/(2*((rrVariableZ x y (3:Fin 4)).eval s)^3)= -y 3
      unfold delta at ha
      field_simp [hp] at ha
      field_simp [hz]
      linear_combination ha/2+y 3*hc/2
#print axioms actual_z2_times_s2
#print axioms actual_z3_times_s2
#print axioms actual_fibers_forward
end RR1296D3ActualFiberMaps