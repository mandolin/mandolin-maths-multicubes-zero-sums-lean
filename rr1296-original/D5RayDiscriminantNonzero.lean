import D5RaySecondGlobalWitness
namespace D5RayDiscriminantNonzero
open D5ActualLocalRay D5RaySecondModified
theorem rational_noncube (s:ℚ):4*s^3+1≠0:=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  intro E
  have H:4*(s:ℚ_[2])^3+1=0:=by exact_mod_cast E
  have H0:4*(s:ℚ_[2])^3= -1:=eq_neg_of_add_eq_zero_left H
  have hs:(s:ℚ_[2])≠0:=by intro Z;rw [Z,zero_pow (by decide:3≠0),mul_zero,zero_add] at H;norm_num at H
  have h4:(4:ℚ_[2]).valuation=2:=by
    rw [show (4:ℚ_[2])=2^2 by ring,Padic.valuation_pow]
    norm_num [Padic.valuation_p]
  have Hneg:(-(1:ℚ_[2])).valuation=0:=by
    have HH:=Padic.valuation_pow (-(1:ℚ_[2])) 2
    rw [show (-(1:ℚ_[2]))^2=1 by ring,Padic.valuation_one] at HH
    omega
  have HH:=congrArg Padic.valuation H0
  rw [Padic.valuation_mul (by norm_num) (pow_ne_zero _ hs),Padic.valuation_pow,h4,Hneg] at HH
  omega

theorem nonzero_discriminant (B S:ℚ)(hB:B≠0): -B*(B^3+4*S^3)/3≠0:=by
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero (neg_ne_zero.mpr hB)
  intro E
  apply rational_noncube (S/B)
  field_simp
  linear_combination E

theorem first_square_class (x y w l z:ℚ)(hC:x^3+y^3+w^3+l^3+z^3=0)(hs:x+y+w+l≠0):
    let s:=x+y+w+l
    let c:ℚ:= -4/3
    let Δ:=((x+y)*(x-y)+(w+l)*(w-l))^2-4*(x+y)*(y+w)*(w+l)*(x+l)
    Δ≠0 ∧ c^3*((z/s)^3+1/4)=Δ*(c/s^2)^2:=by
  dsimp
  let s:=x+y+w+l
  let Δ:=((x+y)*(x-y)+(w+l)*(w-l))^2-4*(x+y)*(y+w)*(w+l)*(x+l)
  have H:Δ= -s*(s^3+4*z^3)/3:=by
    simpa [Δ,s,add_assoc] using first_ray_discriminant x y w l z hC (by norm_num)
  refine ⟨?_,?_⟩
  · change Δ≠0;rw [H];exact nonzero_discriminant s z hs
  · change (-4/3:ℚ)^3*((z/s)^3+1/4)=Δ*((-4/3:ℚ)/s^2)^2
    rw [H]
    have hsn:s≠0:=hs
    field_simp
    ring
#print axioms rational_noncube
#print axioms nonzero_discriminant
#print axioms first_square_class
end D5RayDiscriminantNonzero
