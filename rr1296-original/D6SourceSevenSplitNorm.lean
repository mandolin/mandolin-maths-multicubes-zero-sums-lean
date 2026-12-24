import D6SourceSevenFacesSeed
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem splitN_plus (c V d a b e x y z:R):
 let U:=-c^2*V
 let j:=c*V
 N d (V*a+j*x) (V*b+j*y) (V*e+j*z)=
 V^2*seedR U V d a b e x y z+V*j*seedI U V d a b e x y z:=by
 dsimp only
 unfold seedR seedI N psi
 ring
theorem splitN_minus (c V d a b e x y z:R):
 let U:=-c^2*V
 let j:=c*V
 N d (V*a-j*x) (V*b-j*y) (V*e-j*z)=
 V^2*seedR U V d a b e x y z-V*j*seedI U V d a b e x y z:=by
 dsimp only
 unfold seedR seedI N psi
 ring
theorem splitJ_pm (c V d a b e x y z:R):
 let U:=-c^2*V
 let j:=c*V
 V*seedJ U V d a b e x y z=
 4*(V*a+j*x)*(V*a-j*x)+d*((V*b+j*y)*(V*e-j*z)+(V*b-j*y)*(V*e+j*z)):=by
 dsimp only
 unfold seedJ
 ring
theorem splitN_plus_anchor (d ell J:R)(hJ:J=3*(16+d*d*ell^3)):
 3*N d J 0 (J*ell)=J^4:=by
 unfold N
 linear_combination -J^3*hJ
theorem splitN_minus_anchor (d ell V B:R):
 let T0:=16*V*(4*B+d*ell)
 let R0:=16*V*(4-B*d*ell^2)
 N d (-T0) R0 (ell*T0)=(16*V)^3*(d-4*B^3)*(16+d*d*ell^3)^2:=by
 dsimp only
 unfold N
 ring
theorem splitN_scale (d a b e s:R):N d (s*a) (s*b) (s*e)=s^3*N d a b e:=by unfold N;ring
#print axioms splitN_plus
#print axioms splitN_minus
#print axioms splitJ_pm
#print axioms splitN_plus_anchor
#print axioms splitN_minus_anchor
end AtlasD6SevenActual
