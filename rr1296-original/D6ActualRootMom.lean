import D6ActualExtraSources
set_option linter.all false
namespace D6ActualJbase
variable {K : Type*} [Field K]
def rootMom (a b c : K) (n : Nat) : K :=
  a^(n+1)/((a-b)*(a-c)) + b^(n+1)/((b-a)*(b-c)) + c^(n+1)/((c-a)*(c-b))
theorem rootMom_start (a b c : K) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    rootMom a b c 0=0 ∧ rootMom a b c 1=1 ∧ rootMom a b c 2=a+b+c := by
  have h₁ := sub_ne_zero.mpr hab
  have h₂ := sub_ne_zero.mpr hac
  have h₃ := sub_ne_zero.mpr hbc
  have h₄ := sub_ne_zero.mpr hab.symm
  have h₅ := sub_ne_zero.mpr hac.symm
  have h₆ := sub_ne_zero.mpr hbc.symm
  unfold rootMom
  constructor
  · norm_num; field_simp; ring
  constructor
  · norm_num; field_simp; ring
  · norm_num; field_simp; ring
theorem rootMom_step (a b c : K) (n : Nat) :
    rootMom a b c (n+3)=(a+b+c)*rootMom a b c (n+2)
    -(a*b+a*c+b*c)*rootMom a b c (n+1)+(a*b*c)*rootMom a b c n := by
  simp only [rootMom,pow_succ,div_eq_mul_inv]
  ring
#print axioms rootMom_start
#print axioms rootMom_step
end D6ActualJbase

