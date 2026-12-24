import D5NegativeBothOrders
namespace D5CompanionNormTower
open Polynomial QuadraticAlgebra D5NormCoeffExact D5OuterLocalBridge D5SixNormBridge

variable {R:Type*}[CommRing R]
/-- Actual quadratic companion norm polynomial for X²+αX+α². -/
def compN (α a b:R):R:=a^2-α*a*b+α^2*b^2

/-- The degree-four norm tower identity on both original quadratic
    structures. No separability or field assumption needed. -/
theorem comp_tower (α A a b c e:R):
    compN α (a^2-α^2*b^2+A*(c^2-α^2*e^2))
      (2*a*b-α*b^2+A*(2*c*e-α*e^2))=
    (compN α a b-A*compN α c e)^2+
      A*(2*a*c-α*(a*e+b*c)+2*α^2*b*e)^2:=by
  unfold compN
  ring

/-- Actual norm of the companion beta over the base. -/
theorem comp_beta_norm (α C0 Z:R):
    compN α (C0*Z) (-C0)=C0^2*(Z^2+α*Z+α^2):=by
  unfold compN
  ring

/-- Product of the actual linear/companion norms is exactly beta's
    total cubic norm, with its original scalar. -/
theorem linear_comp_total (α C0 Z:R):
    (C0*(Z-α))*(compN α (C0*Z) (-C0))=C0^3*(Z^3-α^3):=by
  rw [comp_beta_norm]
  ring

#print axioms comp_tower
#print axioms comp_beta_norm
#print axioms linear_comp_total
end D5CompanionNormTower

