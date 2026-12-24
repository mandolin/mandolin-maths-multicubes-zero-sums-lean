import D6SourceSevenFacesSeed
import Mathlib.Algebra.CharP.Basic
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def norm16 (d a b e:R):R:=a^3+2*d*b^3+4*d*d*e^3-6*d*a*b*e
def psi16 (d a b e x y z:R):R:=3*(a*a*x+2*d*b*b*y+4*d*d*e*e*z-2*d*(a*b*z+a*e*y+b*e*x))
def seed2small (U V t h D m d a b e x y z:R):Fin 5→R:=
 let r:=V*norm16 d a b e-U*psi16 d x y z a b e
 let i:=V*psi16 d a b e x y z-U*norm16 d x y z
 let J:=V*a*a+U*x*x+4*d*(V*b*e+U*y*z)
 let B:=4*D^3*m*m
 let X:= -3*(i*t-V*r*h)
 let Y:= -3*(r*t+U*i*h)
 ![B*U+X,B*V+Y,B*U-X,B*V-Y,-6*D*m*J]
theorem seed2_factor16 (U V t h D m d a b e x y z:R):
 coreSeed U V t h (16*D) m
  (seedR U V (8*d) (16*a) (16*b) (16*e) (16*x) (16*y) (16*z))
  (seedI U V (8*d) (16*a) (16*b) (16*e) (16*x) (16*y) (16*z))
  (seedJ U V (8*d) (16*a) (16*b) (16*e) (16*x) (16*y) (16*z)) =
 fun j=>16^4*seed2small U V t h D m d a b e x y z j:=by
 funext j
 fin_cases j <;> simp [coreSeed,seed2small,seedR,seedI,seedJ,N,psi,norm16,psi16] <;> ring
theorem norm16_eq (d a b e:R):N (8*d) a b e=16*norm16 d a b e:=by unfold N norm16;ring
theorem psi16_eq (d a b e x y z:R):psi (8*d) a b e x y z=16*psi16 d a b e x y z:=by unfold psi psi16;ring
#print axioms seed2_factor16
#print axioms norm16_eq
#print axioms psi16_eq
end AtlasD6SevenActual

