import Multicubes.SlotCorrection
namespace Multicubes
variable {R : Type*} [CommRing R]
theorem delta_weighted_scale (l a b e s : R) :
    (l*e)*(l^2*b)-(l*s)*(l^2*a)=l^3*(e*b-s*a) := by ring
theorem gamma_weighted_scale (l U V : R) :
    -((l*U)^3+(l*V)^3)=l^3*(-(U^3+V^3)) := by ring
end Multicubes
