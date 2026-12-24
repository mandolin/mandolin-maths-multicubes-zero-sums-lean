import RR1296D3SupportNonempty
namespace RR1296D3FixedSupportAvoidance
open Multicubes Polynomial RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots
open RR1296D3ActiveSupportConditions RR1296D3Bridge
variable {K : Type*} [Field K] [CharZero K]
def branchAvoid (y : Fin 4 → K) : Prop :=
  y 0^2+1≠0 ∧ y 1^2+1≠0 ∧ y 2≠0 ∧ y 3≠0
theorem active_avoids_fixed_sixth_neg_one (x y : Fin 4 → K) (hg : goodParams x y)
    (hs : branchAvoid y) (g : Fin 4) (a : K)
    (ha : (rrVariableDivisor y g).eval a=0) : a^6≠ -1 := by
  have hn := active_root_nonzero x y g a hg ha
  obtain ⟨_,_,_,hy1,_,hy3p,_⟩ := hg
  obtain ⟨h0,h1,h2,h3⟩ := hs
  intro hA
  rw [actual_root_equations] at ha
  fin_cases g
  · simp at ha
    have E := eq_neg_of_add_eq_zero_left ha
    rw [show (6:Nat)=3*2 by decide,pow_mul,E] at hA
    apply h0
    linear_combination hA
  · simp at ha
    have E := eq_neg_of_add_eq_zero_left ha
    rw [show (6:Nat)=3*2 by decide,pow_mul,E] at hA
    field_simp [hy1] at hA
    apply h1
    linear_combination hA
  · simp at ha
    rw [hA] at ha
    have q : 2*y 2*a^3=0 := by linear_combination ha
    exact mul_ne_zero (mul_ne_zero (by norm_num) h2) (pow_ne_zero _ hn) q
  · simp at ha
    rw [hA] at ha
    unfold delta at ha
    have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    field_simp [hp] at ha
    apply h3
    linear_combination -ha/2
theorem active_avoids_fixed_branchpoints (x y : Fin 4 → K) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) (g : Fin 4) (a : K)
    (ha : (rrVariableDivisor y g).eval a=0) : a^6≠1 := by
  intro h
  have H := active_root_formula x y g a hg ha
  rw [h,sub_self] at H
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (actual_active_Z_nonzero x y hg hx0 hx1 g a ha)) H
theorem weierstrass_fixed_projection (s z U : K)
    (hcurve : 4*z^3=s^6-1) (hz : z=s*U) (hs : s^3=2*U^3) : s^6= -1 := by
  rw [hz] at hcurve
  have H : s^6=4*U^6 := by rw [show (6:Nat)=3*2 by decide,pow_mul,hs]; ring
  have H' : 4*(s*U)^3=8*U^6 := by rw [mul_pow,hs]; ring
  rw [H'] at hcurve
  linear_combination hcurve+2*H
theorem active_avoids_fixed_quartic_conditional (y : Fin 4 → K) (g : Fin 4)
    (u a : K) (q : Nat) (ha : (rrVariableDivisor y g).eval a=0)
    (hcop : IsCoprime (rrVariableDivisor y g) (quarticD u q)) :
    (quarticD u q).eval a≠0 := by
  intro hb
  obtain ⟨P,Q,h⟩ := hcop
  have H := congrArg (Polynomial.eval a) h
  simp [ha,hb] at H
#print axioms active_avoids_fixed_sixth_neg_one
#print axioms active_avoids_fixed_branchpoints
#print axioms weierstrass_fixed_projection
#print axioms active_avoids_fixed_quartic_conditional
end RR1296D3FixedSupportAvoidance