import D6SourceSevenUnit3GateRoot
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def m3Perturb (U V t h m3 a b c e:R):R:=
 m3+3*(c*(2*t+9*c)+(U*b+V*a+9*a*b)*(h+9*e)^2+U*V*e*(2*h+9*e))
theorem unit3_m_perturb (U V t h m3 a b c e:R)(hm:t*t+U*V*h*h=3*m3):
 (t+9*c)^2+(U+9*a)*(V+9*b)*(h+9*e)^2=3*m3Perturb U V t h m3 a b c e:=by
 unfold m3Perturb
 linear_combination hm
theorem unit3_m_perturb_mod3 [CharP R 3] (U V t h m3 a b c e:R):
 m3Perturb U V t h m3 a b c e=m3:=by
 unfold m3Perturb
 rw [show (3:R)=0 from CharP.cast_eq_zero R 3,zero_mul,add_zero]
def seed3_small (U V t h D m r i J:R):Fin 5→R:=
 ![3*64*D^3*m^2*U-(i*t-V*r*h),3*64*D^3*m^2*V-(r*t+U*i*h),
  3*64*D^3*m^2*U+(i*t-V*r*h),3*64*D^3*m^2*V+(r*t+U*i*h),-3*8*D*m*J]
theorem seed3_factor4 (U V t h D m d a b e x y z:R):
 coreSeed U V t h (3*D) (3*m)
  (seedR U V d (3*a) (3*b) (3*e) (3*x) (3*y) (3*z))
  (seedI U V d (3*a) (3*b) (3*e) (3*x) (3*y) (3*z))
  (seedJ U V d (3*a) (3*b) (3*e) (3*x) (3*y) (3*z)) =
 fun j=>3^4*seed3_small U V t h D m (seedR U V d a b e x y z)
  (seedI U V d a b e x y z) (seedJ U V d a b e x y z) j:=by
 funext j
 fin_cases j <;> simp [coreSeed,seed3_small,seedR,seedI,seedJ,N,psi] <;> ring
theorem seed3_small_zero [IsDomain R][CharP R 3] (U V j θ t h D m a b e x y z:R)
 (hV:V≠0)(hj:U*V= -j^2)(ht:t=j*h)
 (hr:V*a-j*x+θ*(V*b-j*y)+θ^2*(V*e-j*z)=0):
 seed3_small U V t h D m (seedR U V (θ^3) a b e x y z) (seedI U V (θ^3) a b e x y z) (seedJ U V (θ^3) a b e x y z)=0:=by
 have hc:=char3_XY U V j θ t h a b e x y z hV hj ht hr
 dsimp only at hc
 have h3:(3:R)=0:=CharP.cast_eq_zero R 3
 funext k
 fin_cases k <;> simp [seed3_small,h3,hc.1,hc.2]
#print axioms unit3_m_perturb
#print axioms seed3_factor4
#print axioms seed3_small_zero
end AtlasD6SevenActual
