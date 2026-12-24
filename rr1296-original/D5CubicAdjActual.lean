import D5D2PhaseExact
namespace D5CubicAdjActual
open Polynomial D5NormDivisibility D5NormCoeffExact
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Actual multiplication of the two degree-two representatives. -/
theorem quad_mul (d r a e x y z:R):
    AdjoinRoot.mk (cubicP d) (quad r a e)*AdjoinRoot.mk (cubicP d) (quad x y z)=
    AdjoinRoot.mk (cubicP d) (quad (r*x+d*(a*z+e*y)) (r*y+a*x+d*e*z) (r*z+a*y+e*x)):=by
  rw [←map_mul,AdjoinRoot.mk_eq_mk]
  refine ⟨C (a*z+e*y)+C (e*z)*X,?_⟩
  unfold cubicP quad
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

/-- Actual cubic adjugate as a degree-two polynomial; works in split,
    ramified, and non-reduced cubic quotients. -/
theorem quad_adj (d r a e:R):
    AdjoinRoot.mk (cubicP d) (quad r a e)*
    AdjoinRoot.mk (cubicP d) (quad (r^2-d*a*e) (d*e^2-r*a) (a^2-r*e))=
    AdjoinRoot.of (cubicP d) (N d r a e):=by
  rw [quad_mul]
  have h0:r*(r^2-d*a*e)+d*(a*(a^2-r*e)+e*(d*e^2-r*a))=N d r a e:=by unfold N;ring
  have h1:r*(d*e^2-r*a)+a*(r^2-d*a*e)+d*e*(a^2-r*e)=0:=by ring
  have h2:r*(a^2-r*e)+a*(d*e^2-r*a)+e*(r^2-d*a*e)=0:=by ring
  rw [h0,h1,h2]
  simp [quad]

/-- An invertible cubic norm supplies an actual unit representative. -/
theorem quad_unit (d r a e:R)(h:IsUnit (N d r a e)):
    IsUnit (AdjoinRoot.mk (cubicP d) (quad r a e)):=by
  have H:IsUnit (AdjoinRoot.mk (cubicP d) (quad r a e)*AdjoinRoot.mk (cubicP d)
      (quad (r^2-d*a*e) (d*e^2-r*a) (a^2-r*e))):=by
    rw [quad_adj]
    exact h.map (AdjoinRoot.of (cubicP d))
  exact isUnit_of_mul_isUnit_left H

#print axioms quad_mul
#print axioms quad_adj
#print axioms quad_unit
end D5CubicAdjActual
