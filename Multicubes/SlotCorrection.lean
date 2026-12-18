import Multicubes.GammaOffset
namespace Multicubes
variable {R : Type*} [CommRing R]

theorem delta_tangent_offset (l k e s E S r : R) :
    l*(e*(l*k*S+r*s)-s*(l*k*E+r*e))+
      l^2*k*(E*s-S*e)=0 := by ring

theorem delta_tangent_quotient (m l k e s E S r : R) :
    (l*e+m*E)*(l^2*k*s+m*(l*k*S+r*s))-
    (l*s+m*S)*(l^2*k*e+m*(l*k*E+r*e)) =
      m^2*r*(E*s-S*e) := by ring

theorem gamma_tangent_offset (H S v a b r : R) :
    v^3*(-3*(S^4*a+H^4*b))+
      3*((-S^2*v)^2*(v*a+H^4*r)+(H^2*v)^2*(v*b-S^4*r))=0 := by ring

theorem gamma_tangent_quotient (n H S Z Q v m a b r : R)
    (h : 4*Z^3-S^6+H^6=n*Q)
    (hq : Q = -3*(S^4*a+H^4*b)) :
    -((-S^2*v+m*(v*a+H^4*r))^3+
      (H^2*v+m*(v*b-S^4*r))^3)+v^3*Q*(n-m)-4*(Z*v)^3 =
      m^2*gammaCubicQuot m (-S^2*v) (H^2*v) (v*a+H^4*r) (v*b-S^4*r) := by
  apply gamma_corrected_second n H S Z Q v m _ _ h
  rw [hq]
  exact gamma_tangent_offset H S v a b r

end Multicubes
