import RR1296D3ActualPointDivisor
namespace RR1296D3FixedQuarticDisjoint
open Polynomial RR1296D3Bridge RR1296D3Constants
variable {K : Type*} [Field K] [CharZero K]
private theorem quartic_positive_eval (u a : K) :
    2*(quarticD u 6).eval a = 2*a^4+2*(u+u^2)*a^3+(4+2*u+u^2)*a^2+(2+2*u+u^2)*a+u^2 := by
  simp [quarticD] <;> ring
private theorem quartic_negative_eval (u a : K) :
    2*(quarticD u 7).eval a = 2*a^4-2*(u+u^2)*a^3+(4+2*u+u^2)*a^2-(2+2*u+u^2)*a+u^2 := by
  simp [quarticD] <;> ring
private theorem cert_sixth_neg (u a : K) (hu : u^3=2)
    (hq : 2*a^4 + 2*a^3*u^2 + 2*a^3*u + a^2*u^2 + 2*a^2*u + 4*a^2 + a*u^2 + 2*a*u + 2*a + u^2=0) (hl : a^6 + 1=0) : False := by
  have H : (3140:K)=0 := by
    linear_combination (-266*a^5*u^2 - 478*a^5*u - 434*a^5 + 245*a^4*u^2 + 275*a^4*u - 220*a^4 + 109*a^3*u^2 + 7*a^3*u - 194*a^3 - 88*a^2*u^2 + 196*a^2*u - 722*a^2 + 205*a*u^2 + 935*a*u - 120*a - 383*u^2 - 39*u - 1162)*hq + (532*a^3*u^2 + 956*a^3*u + 868*a^3 + 1334*a^2*u^2 + 1382*a^2*u + 3416*a^2 + 2126*a*u^2 + 2758*a*u + 2064*a + 1162*u^2 + 766*u + 3218)*hl + (532*a^8*u + 1488*a^8 - 224*a^7*u - 30*a^7 - 197*a^6*u + 13*a^6 + 88*a^5*u - 728*a^5 - 676*a^4*u - 2800*a^4 + 540*a^3*u - 528*a^3 + 266*a^2*u - 736*a^2 + 178*a*u - 130*a + 383*u + 39)*hu
  norm_num at H
private theorem cert_opposite (u a : K) (hu : u^3=2)
    (hq : 2*a^4 + 2*a^3*u^2 + 2*a^3*u + a^2*u^2 + 2*a^2*u + 4*a^2 + a*u^2 + 2*a*u + 2*a + u^2=0) (hl : 2*a^4 - 2*a^3*u^2 - 2*a^3*u + a^2*u^2 + 2*a^2*u + 4*a^2 - a*u^2 - 2*a*u - 2*a + u^2=0) : False := by
  have H : (620:K)=0 := by
    linear_combination (-87*a^3*u^2 + 104*a^3*u - 78*a^3 - 26*a^2*u^2 + 252*a^2*u - 34*a^2 - 123*a*u^2 + 131*a*u - 292*a + 155*u)*hq + (87*a^3*u^2 - 104*a^3*u + 78*a^3 - 26*a^2*u^2 + 252*a^2*u - 34*a^2 + 123*a*u^2 - 131*a*u + 292*a + 155*u)*hl + (348*a^6*u - 68*a^6 + 718*a^4*u - 292*a^4 + 298*a^2*u - 584*a^2 - 310)*hu
  norm_num at H
theorem quartic_positive_avoids_neg_sixth (u a : K) (hu : u^3=2) (h : (quarticD u 6).eval a=0) : a^6≠ -1 := by
  intro ha
  apply cert_sixth_neg u a hu
  · have H := quartic_positive_eval u a
    rw [h,mul_zero] at H
    linear_combination -H
  · linear_combination ha
theorem quartic_negative_avoids_neg_sixth (u a : K) (hu : u^3=2) (h : (quarticD u 7).eval a=0) : a^6≠ -1 := by
  intro ha
  apply quartic_positive_avoids_neg_sixth u (-a) hu
  · have H := quartic_negative_eval u a
    have H' := quartic_positive_eval u (-a)
    rw [h,mul_zero] at H
    apply (mul_eq_zero.mp (show 2*(quarticD u 6).eval (-a)=0 from by linear_combination H'-H)).resolve_left (by norm_num)
  · rw [show (-a)^6=a^6 by ring]; exact ha
theorem quartic_opposite_disjoint (u a : K) (hu : u^3=2) (h : (quarticD u 6).eval a=0) : (quarticD u 7).eval a≠0 := by
  intro h7
  apply cert_opposite u a hu
  · have H := quartic_positive_eval u a; rw [h,mul_zero] at H; linear_combination -H
  · have H := quartic_negative_eval u a; rw [h7,mul_zero] at H; linear_combination -H
theorem quartic_avoids_zero (u : K) (hu : u^3=2) (q : ℕ) : (quarticD u q).eval 0≠0 := by
  have hu0 : u≠0 := by intro h; rw [h] at hu; norm_num at hu
  by_cases h : q=6 <;> simp [quarticD,h,hu0]
theorem quartic_avoids_branchpoints (u a : K) (hu : u^3=2) (q : ℕ) (h : a ∈ (quarticD u q).roots) : a^6≠1 := by
  intro ha
  have H := actual_quartic_constants u a q hu h
  rw [ha,sub_self] at H
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ H.2) H.1
#print axioms quartic_positive_avoids_neg_sixth
#print axioms quartic_negative_avoids_neg_sixth
#print axioms quartic_opposite_disjoint
#print axioms quartic_avoids_zero
#print axioms quartic_avoids_branchpoints
end RR1296D3FixedQuarticDisjoint