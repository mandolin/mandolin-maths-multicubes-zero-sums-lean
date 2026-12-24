import D6SourceSevenFacesSeed
import Mathlib.Algebra.CharP.Basic
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem char3_N_root [CharP R 3] (d a b e θ:R)(hd:d=θ^3):
 N d a b e=(a+θ*b+θ^2*e)^3:=by
 rw [hd]
 unfold N
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 linear_combination (5*a^3+θ^3*b^3-4*θ^3*a*b*e - a^2*(θ*b+θ^2*e) - a*(θ*b+θ^2*e)^2 - (θ*b)^2*(θ^2*e) - (θ*b)*(θ^2*e)^2)*h3
theorem char3_psi_zero [CharP R 3] (d a b e x y z:R):
 psi d a b e x y z=0:=by unfold psi; rw [show (3:R)=0 from CharP.cast_eq_zero R 3,zero_mul]
theorem char3_XY [IsDomain R][CharP R 3] (U V j θ t h a b e x y z:R)
 (hV:V≠0)(hj:U*V= -j^2)(ht:t=j*h)
 (hr:V*a-j*x+θ*(V*b-j*y)+θ^2*(V*e-j*z)=0):
 let d:=θ^3
 let r:=seedR U V d a b e x y z
 let i:=seedI U V d a b e x y z
 i*t-V*r*h=0 ∧ r*t+U*i*h=0:=by
 dsimp only
 unfold seedR seedI
 simp only [char3_psi_zero,mul_zero,sub_zero,zero_sub]
 rw [char3_N_root _ _ _ _ θ rfl,char3_N_root _ _ _ _ θ rfl,ht]
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 have hh:V^3*(a+θ*b+θ^2*e)^3-j^3*(x+θ*y+θ^2*z)^3=0:=by
   have he:V*(a+θ*b+θ^2*e)-j*(x+θ*y+θ^2*z)=0:=by linear_combination hr
   have he':V*(a+θ*b+θ^2*e)=j*(x+θ*y+θ^2*z):=sub_eq_zero.mp he
   have hcube:=congrArg (fun q:R=>q^3) he'
   simpa only [mul_pow] using sub_eq_zero.mpr hcube
 constructor
 · apply (mul_eq_zero.mp (show V*((-(U*(x+θ*y+θ^2*z)^3))*(j*h)-V*(V*(a+θ*b+θ^2*e)^3)*h)=0 by
       linear_combination (-h)*hh -j*h*(x+θ*y+θ^2*z)^3*hj)).resolve_left hV
 · apply (mul_eq_zero.mp (show V^2*(V*(a+θ*b+θ^2*e)^3*(j*h)+U*(-(U*(x+θ*y+θ^2*z)^3))*h)=0 by
       linear_combination j*h*hh -(U*V-j^2)*(x+θ*y+θ^2*z)^3*h*hj)).resolve_left (pow_ne_zero _ hV)
theorem p3_gate_bracket [CharP R 3] (V Z:R):
 let A:=1+Z^6
 let L:=V*(Z+Z^3)
 let R0:=V*(Z^4-1)
 16*V*A*L-Z^3*L^2-4*Z*R0^2+4*Z^2*R0*L=0:=by
 dsimp only
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 linear_combination (5*V^2*Z^9+6*V^2*Z^7+V^2*Z^5+4*V^2*Z^3+4*V^2*Z)*h3
#print axioms char3_XY
#print axioms p3_gate_bracket
end AtlasD6SevenActual


