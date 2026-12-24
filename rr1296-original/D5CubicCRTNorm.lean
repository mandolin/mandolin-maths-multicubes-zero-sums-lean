import D5CubicCompResidue
namespace D5CubicCRTNorm
open D5NormDivisibility
variable {R:Type*}[CommRing R]

/-- Genuine scalar norm factorization at the same simple root; valid
    even when neither linear component is an invertible element. -/
theorem norm_factor (α r a e:R):
    N (α^3) r a e=(r+α*a+α^2*e)*
      ((r-α^2*e)^2-α*(r-α^2*e)*(a-α*e)+α^2*(a-α*e)^2):=by
  unfold N
  ring

/-- Explicit inverse of the integral three-coordinate CRT map. -/
theorem lift_coords (α k v r a:R)(hk:k*(3*α^2)=1):
    let e:=k*(v-r-α*a)
    let A:=a+α*e
    let B:=r+α^2*e
    B+α*A+α^2*e=v ∧ B-α^2*e=r ∧ A-α*e=a:=by
  dsimp
  constructor
  · linear_combination (v-r-α*a)*hk
  · constructor <;> ring

theorem mul_eval (α r a e x y z:R):
    let d:=α^3
    let B:=r*x+d*(a*z+e*y)
    let A:=r*y+a*x+d*e*z
    let E:=r*z+a*y+e*x
    B+α*A+α^2*E=(r+α*a+α^2*e)*(x+α*y+α^2*z) ∧
    B-α^2*E=(r-α^2*e)*(x-α^2*z)-α^2*(a-α*e)*(y-α*z) ∧
    A-α*E=(r-α^2*e)*(y-α*z)+(a-α*e)*(x-α^2*z)-α*(a-α*e)*(y-α*z):=by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ring

theorem coords_injective (α r a e x y z:R)(hu:IsUnit (3*α^2))
    (h₀:r+α*a+α^2*e=x+α*y+α^2*z)
    (h₁:r-α^2*e=x-α^2*z)(h₂:a-α*e=y-α*z):
    r=x ∧ a=y ∧ e=z:=by
  have H:(3*α^2)*(e-z)=0:=by linear_combination h₀-h₁-α*h₂
  obtain ⟨k,hk⟩:=hu
  rw [←hk] at H
  have hE:e=z:=sub_eq_zero.mp (k.mul_right_inj.mp (H.trans (mul_zero _).symm))
  refine ⟨?_,?_,hE⟩
  · linear_combination h₁+α^2*hE
  · linear_combination h₂+α*hE

#print axioms norm_factor
#print axioms lift_coords
#print axioms mul_eval
#print axioms coords_injective
end D5CubicCRTNorm
