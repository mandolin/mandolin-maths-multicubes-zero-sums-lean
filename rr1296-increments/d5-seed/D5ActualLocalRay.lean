import D5SeedFiberProof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
namespace D5ActualLocalRay
variable {K:Type*}[Field K]

/-- First ray-prime discriminant, in actual P0 coordinates. -/
theorem first_ray_discriminant (x y w l z :K)
    (hC:x^3+y^3+w^3+l^3+z^3=0) (h3:(3:K)≠0) :
    let u:=x+y
    let v:=w+l
    let s:=u+v
    ((u*(x-y)+v*(w-l))^2-4*u*(y+w)*v*(x+l)) =
      -s*(s^3+4*z^3)/3 := by
  dsimp
  apply (eq_div_iff h3).2
  linear_combination 4*(x+y+w+l)*hC

/-- Second ray-prime actual G2 discriminant, scaled by B^4.
    Denominator free, valid even without dividing B. -/
theorem second_ray_discriminant (x y w l z :K)
    (hC:x^3+y^3+w^3+l^3+z^3=0) :
    let B:=x+w
    let v:=y+z
    let A:=y+l
    3*((B*(x-w))^2-4*(B*A)*(v*(z+l))) =
       -B*(B^3+4*(v+l)^3) := by
  dsimp
  linear_combination 4*(x+w)*hC

/-- At a new D2' prime, both center coordinates and J2' are units.
    This is the actual K' denominator condition. -/
theorem second_pivot_units (B v p q a k :K)
    (hB:B≠0)(hv:v≠0)(hK:B*p^2+v*q^2≠0)
    (hpair:a≠0 ∨ k≠0)
    (hD:a^2+v*B*k^2=0) :
    a≠0 ∧ k≠0 ∧ p*a+v*q*k≠0 := by
  have ha:a≠0:=by
    intro ha
    rw [ha,zero_pow (by decide:2≠0),zero_add] at hD
    exact hpair.elim (fun H=>H ha) (fun H=>mul_ne_zero (mul_ne_zero hv hB) (pow_ne_zero _ H) hD)
  have hk:k≠0:=by
    intro hk
    rw [hk,zero_pow (by decide:2≠0),mul_zero,add_zero] at hD
    exact pow_ne_zero _ ha hD
  refine ⟨ha,hk,?_⟩
  intro hJ
  have H:v*k^2*(B*p^2+v*q^2)=0:=by
    linear_combination p^2*hD-(p*a-v*q*k)*hJ
  exact mul_ne_zero (mul_ne_zero hv (pow_ne_zero _ hk)) hK H

/-- Explicit cubic residue square root in arbitrary commutative ring of
    characteristic prime to 6, with actual normalization 3L=2+4xi-4xi². -/
theorem local_D2_square (xi : K)(h:4*xi^3+1=0)(h3:(3:K)≠0) :
    let L:=(2+4*xi-4*xi^2)/3
    L^2=(-4/3)*(-1-xi) := by
  dsimp
  have H:(2+4*xi-4*xi^2)^2=12*(1+xi):=by
    linear_combination (4*xi-8)*h
  field_simp
  linear_combination H

/-- Cubic norm, using det of multiplication by a+b xi+c xi² and xi³=d. -/
def cubicNorm (d a b c:K):K:=a^3+d*b^3+d^2*c^3-3*d*a*b*c

theorem local_D2_square_norm (h3:(3:K)≠0)(h4:(4:K)≠0) :
    cubicNorm (-1/4:K) (2/3) (4/3) (-4/3)=(-4/3) := by
  unfold cubicNorm
  field_simp
  ring

#print axioms first_ray_discriminant
#print axioms second_ray_discriminant
#print axioms second_pivot_units
#print axioms local_D2_square
#print axioms local_D2_square_norm
end D5ActualLocalRay
