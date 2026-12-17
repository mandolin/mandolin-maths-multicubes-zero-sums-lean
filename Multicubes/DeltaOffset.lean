import Multicubes.JetGeneral
namespace Multicubes
variable {R : Type*} [CommRing R]

def deltaOffsetQuot (m l k e s A B E S : R) : R :=
  l*(e*B-s*A)+l^2*k*(E*s-S*e)+m*(E*B-S*A)

theorem deltaOffset_factor (m l k e s A B E S : R) :
    (l*e+m*E)*(l^2*k*s+m*B) -
    (l*s+m*S)*(l^2*k*e+m*A) =
      m*deltaOffsetQuot m l k e s A B E S := by
  unfold deltaOffsetQuot
  ring

theorem deltaOffset_second (m l k e s A B E S : R)
    (h : l*(e*B-s*A)+l^2*k*(E*s-S*e)=0) :
    (l*e+m*E)*(l^2*k*s+m*B) -
    (l*s+m*S)*(l^2*k*e+m*A) = m^2*(E*B-S*A) := by
  rw [deltaOffset_factor]
  unfold deltaOffsetQuot
  rw [h]
  ring

end Multicubes
