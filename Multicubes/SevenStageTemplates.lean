import Multicubes.SevenStageCRTRecovery
namespace Multicubes
variable {R : Type*} [CommRing R]

def gammaSlot (H S Z v a b e h a1 b1 a2 b2 : R) : Fin 12 → R :=
  let U := -S^2*v
  let V := H^2*v
  let j := S*H*v
  let α := Z*v
  ![U,V,j*(a+α*(e-b)),V*(a-α*(e+b)),j*(b+e),V*(b-e),j*h,h,a1,b1,a2,b2]

def deltaSlot (x y z w k e s a1 b1 a2 b2 : R) : Fin 12 → R :=
  let U := x+z
  let V := y+w
  let X := x-z
  let Y := y-w
  ![U,V,k*(4*e),k*(4*s),4*e,4*s,3*(V*e*Y-U*s*X),3*(e*X+s*Y),a1,b1,a2,b2]

theorem gammaSlot_corrected_cubic (n H S Z Q v t : R)
    (h : 4*Z^3-S^6+H^6=n*Q) :
    -((-S^2*v)^3+(H^2*v)^3)+v^3*Q*(n-t) =
      4*(Z*v)^3-v^3*Q*t := by
  linear_combination -v^3 * h

theorem deltaSlot_determinant (x y z w k e s a1 b1 a2 b2 : R) :
    deltaSlot x y z w k e s a1 b1 a2 b2 4 *
    deltaSlot x y z w k e s a1 b1 a2 b2 3 -
    deltaSlot x y z w k e s a1 b1 a2 b2 5 *
    deltaSlot x y z w k e s a1 b1 a2 b2 2 = 0 := by
  simp [deltaSlot]
  ring

end Multicubes
