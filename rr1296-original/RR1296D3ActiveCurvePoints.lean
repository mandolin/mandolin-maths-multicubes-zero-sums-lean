import RR1296D3ActiveFiberRemainder
import RR1296D3Separable
namespace RR1296D3ActiveCurvePoints
open Multicubes Polynomial RR1296D3Bridge
open RR1296D3ActiveFiberRemainder RR1296D3ZRest
variable {K : Type*} [Field K] [CharZero K]
def goodParams (x y : Fin 4 → K) : Prop :=
  (∀ j : Fin 3, y j.castSucc ^ 2 = 4*x j.castSucc^3+1) ∧
  y 3^2=x 3^3+4 ∧ y 0≠0 ∧ y 1≠0 ∧ x 2≠0 ∧ y 3+2≠0 ∧ y 3-2≠0

theorem active_root_formula (x y : Fin 4 → K) (g : Fin 4) (a : K)
    (hg : goodParams x y) (ha : (rrVariableDivisor y g).eval a=0) :
    4*((rrVariableZ x y g).eval a)^3=a^6-1 := by
  obtain ⟨hE,hE3,hy0,hy1,hx2,hy3p,hy3m⟩ := hg
  have hE0 := hE 0
  have hE1 := hE 1
  have hE2 := hE 2
  change y 0^2=4*x 0^3+1 at hE0
  change y 1^2=4*x 1^3+1 at hE1
  change y 2^2=4*x 2^3+1 at hE2
  fin_cases g
  · change (X^3+C (y 0):Polynomial K).eval a=0 at ha
    simp at ha
    change 4*(C (x 0):Polynomial K).eval a ^ 3=a^6-1
    simp only [eval_C]
    have H : a^3 = -y 0 := eq_neg_of_add_eq_zero_left ha
    rw [show (6:Nat)=3*2 by decide,pow_mul,H]
    linear_combination -hE0
  · change (X^3+C ((y 1)⁻¹):Polynomial K).eval a=0 at ha
    simp at ha
    change 4*((C (-x 1)*X^2:Polynomial K).eval a)^3=a^6-1
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    have H : a^3 = -(y 1)⁻¹ := eq_neg_of_add_eq_zero_left ha
    have Ha : a^6=(y 1)⁻¹^2 := by rw [show (6:Nat)=3*2 by decide,pow_mul,H]; ring
    rw [show 4*(-x 1*a^2)^3 = -4*x 1^3*a^6 by ring,Ha]
    field_simp [hy1]
    linear_combination hE1
  · change (X^6+C (2*y 2)*X^3+1:Polynomial K).eval a=0 at ha
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_one] at ha
    change 4*((rrVariableZ x y (2:Fin 4)).eval a)^3=a^6-1
    rw [original_z2_reduced]
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    have hz : -2*(-(x 2)⁻¹/4)*(a^4+y 2*a)=a*(a^3+y 2)/(2*x 2) := by
      field_simp [hx2]
      ring
    rw [hz]
    have hsq : (a^3+y 2)^2=4*x 2^3 := by linear_combination ha+hE2
    have hcube : (a^3+y 2)^3=(4*x 2^3)*(a^3+y 2) := by rw [pow_succ,hsq]
    rw [div_pow,mul_pow,hcube]
    field_simp [hx2]
    linear_combination 8*ha
  · let d : K := (2-y 3)/(2+y 3)
    have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    have hm : 2-y 3≠0 := by
      intro h
      apply hy3m
      linear_combination -h
    have hd : d≠0 := div_ne_zero hm hp
    change (X^6+C d:Polynomial K).eval a=0 at ha
    simp only [eval_add,eval_pow,eval_X,eval_C] at ha
    have hA : a^6 = -d := eq_neg_of_add_eq_zero_left ha
    have hA12 : a^12=d^2 := by rw [show (12:Nat)=6*2 by decide,pow_mul,hA]; ring
    change 4*((rrVariableZ x y (3:Fin 4)).eval a)^3=a^6-1
    rw [original_z3_reduced]
    change 4*((C (-(-(x 3)*d⁻¹/4)*(1+d))*X^4 : Polynomial K).eval a)^3=a^6-1
    simp only [eval_mul,eval_C,eval_pow,eval_X]
    rw [show 4*(-(-(x 3)*d⁻¹/4)*(1+d)*a^4)^3 =
      x 3^3*(1+d)^3*a^12/(16*d^3) by field_simp [hd]; ring,hA12,hA]
    field_simp [hd]
    dsimp [d]
    field_simp [hp]
    linear_combination -64*hE3
#print axioms active_root_formula
end RR1296D3ActiveCurvePoints