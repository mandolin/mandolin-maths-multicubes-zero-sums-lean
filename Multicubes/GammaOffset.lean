import Multicubes.DeltaOffset
namespace Multicubes
variable {R : Type*} [CommRing R]

def gammaCubicQuot (m U V A B : R) : R :=
  -3*U*A^2-3*V*B^2-m*(A^3+B^3)

theorem gamma_cubic_offset (m U V A B : R) :
    -((U+m*A)^3+(V+m*B)^3) =
      -(U^3+V^3)-3*m*(U^2*A+V^2*B)+m^2*gammaCubicQuot m U V A B := by
  unfold gammaCubicQuot
  ring

theorem gamma_corrected_offset (n H S Z Q v m A B : R)
    (h : 4*Z^3-S^6+H^6=n*Q) :
    -((-S^2*v+m*A)^3+(H^2*v+m*B)^3)+v^3*Q*(n-m) =
      4*(Z*v)^3-m*(v^3*Q+3*((-S^2*v)^2*A+(H^2*v)^2*B))+
      m^2*gammaCubicQuot m (-S^2*v) (H^2*v) A B := by
  rw [gamma_cubic_offset]
  linear_combination -v^3*h

theorem gamma_corrected_second (n H S Z Q v m A B : R)
    (h : 4*Z^3-S^6+H^6=n*Q)
    (hl : v^3*Q+3*((-S^2*v)^2*A+(H^2*v)^2*B)=0) :
    -((-S^2*v+m*A)^3+(H^2*v+m*B)^3)+v^3*Q*(n-m)-4*(Z*v)^3 =
      m^2*gammaCubicQuot m (-S^2*v) (H^2*v) A B := by
  rw [gamma_corrected_offset n H S Z Q v m A B h, hl]
  ring

end Multicubes
