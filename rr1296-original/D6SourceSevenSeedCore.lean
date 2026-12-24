import D6SourceSevenMacro
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
def N (d a b e:R):R:=16*a^3+4*d*b^3+d*d*e^3-12*d*a*b*e
def psi (d a b e x y z:R):R:=3*(16*a*a*x+4*d*b*b*y+d*d*e*e*z-4*d*(a*b*z+a*e*y+b*e*x))
def seedR (U V d a b e x y z:R):R:=V*N d a b e-U*psi d x y z a b e
def seedI (U V d a b e x y z:R):R:=V*psi d a b e x y z-U*N d x y z
def seedJ (U V d a b e x y z:R):R:=4*(V*a*a+U*x*x)+2*d*(V*b*e+U*y*z)
def coreSeed (U V t h D m r i J:R):Fin 5→R:=
 let X:= -3*(i*t-V*r*h)
 let Y:= -3*(r*t+U*i*h)
 let Z:= -24*D*m*J
 let B:=64*D^3*m*m
 ![B*U+X,B*V+Y,B*U-X,B*V-Y,Z]
theorem coreSeed_cube (U V t h D d r i J:R):
 let m:=t*t+U*V*h*h
 cube (coreSeed U V t h D m r i J)=
 128*D^3*m^3*(27*(U*i*i+V*r*r-4*J^3)-4096*d*D^6*m^3) + 2*(64*D^3*m*m)^3*(U^3+V^3+d):=by
 dsimp only
 unfold cube coreSeed
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
 ring
theorem coreSeed_valid (U V t h D d r i J:R)
 (hd:U^3+V^3+d=0)
 (hn:let m:=t*t+U*V*h*h;27*(U*i*i+V*r*r-4*J^3)=4096*d*D^6*m^3):
 cube (coreSeed U V t h D (t*t+U*V*h*h) r i J)=0:=by
 rw [coreSeed_cube,hd]
 dsimp only at hn
 rw [hn,sub_self,mul_zero,mul_zero,zero_add]
#print axioms coreSeed_cube
#print axioms coreSeed_valid
end AtlasD6SevenActual
