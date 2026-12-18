import Mathlib
namespace Multicubes
variable {R : Type*} [CommRing R]
theorem rr_norm_identity (a b c z P : R) (h : z^3=P) :
    (a+b*z+c*z^2)*(a^2-P*b*c+(P*c^2-a*b)*z+(b^2-a*c)*z^2) =
    a^3+P*b^3+P^2*c^3-3*P*a*b*c := by
  rw [← h]
  ring
end Multicubes
