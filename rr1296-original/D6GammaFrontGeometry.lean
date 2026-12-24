import D6GammaFrontStage
namespace AtlasD6GammaFrontGeometry
open AtlasD6GammaSplitBase
variable {K:Type*}[Field K][CharZero K]
def Z (r z:K):K:= -1-r*(1+z)
def Xf (r z:K):K:=r*(1+2*z)
def yf (r z:K):K:=1+2*r*(1+z)
def Q (z C:K):K:=3*(1+z)^2+8*(1+2*z)*C+8*(1+z)*C^2-16*C^4/9
def d0 (r z:K):K:= -(1+r^3*(1+4*z^3))/4
def B0 (r z C:K):K:= -(3+4*r*C^2/3+Z r z)/2
def k0 (r z C L:K):K:=(B0 r z C)^2+r*L^2
def ff (r z C L:K):K:=3*Xf r z/2+yf r z*C-Z r z*L
lemma wh_polar (r z C L:K)(hL:L^2=r*Q z C/4):
 let B:=B0 r z C
 let k:=k0 r z C L
 let f:=ff r z C L
 let d:=d0 r z
 k^2/4+r*f^2+2*B*d+Z r z*(d-B*k+2*r*L*f)=0:=by
 dsimp [k0,ff,B0,d0,Q,Z,Xf,yf]
 unfold Q at hL
 linear_combination (-r*(-16*C^4*r^2+72*C^2*r^2*z+72*C^2*r^2-144*C*r^2*z-72*C*r^2-36*L^2*r+27*r^2*z^2+54*r^2*z+27*r^2+432*r*z+432*r+216)/144)*hL
lemma wh_pair (r z C L j:K)(hj:j^2= -r)(hL:L^2=r*Q z C/4):
 let B:=B0 r z C
 let k:=k0 r z C L
 let f:=ff r z C L
 let a:= -k/2+j*f
 let b:=B+j*L
 let v:=B-j*L
 let d:=d0 r z
 a*am a b v+d*(b+v)+Z r z*A1 d a b v=0:=by
 dsimp only
 let B:=B0 r z C
 let k:=k0 r z C L
 let f:=ff r z C L
 let d:=d0 r z
 let a:= -k/2+j*f
 let b:=B+j*L
 let v:=B-j*L
 change a*am a b v+d*(b+v)+Z r z*A1 d a b v=0
 have hk:b*v=k:=by unfold b v k k0 B;linear_combination -L^2*hj
 have ha:am a b v= -k/2-j*f:=by unfold am a;rw [hk];ring
 have hA:A1 d a b v=d-B*k+2*r*L*f:=by
  have hEq:A1 d a b v=d+b*(am a b v)+a*v:=by unfold A1 am;ring
  rw [hEq,ha]
  unfold a b v
  linear_combination -2*L*f*hj
 rw [ha,hA]
 have h:=wh_polar r z C L hL
 change k^2/4+r*f^2+2*B*d+Z r z*(d-B*k+2*r*L*f)=0 at h
 unfold a b v
 linear_combination h-f^2*hj
def yy (r z:K):K:=1+2*r*z
def xx (r z:K):K:=2+Xf r z
lemma geom_norm (r z j:K)(hj:j^2= -r):
 d0 r z-(Z r z)^3=3*(yy r z+j*xx r z)*(yy r z-j*xx r z)/4:=by
 unfold d0 Z yy xx Xf
 linear_combination (3*(2+r*(1+2*z))^2/4)*hj
lemma geom1 (r z j:K)(hj:j^2= -r):
 1+((yy r z+j*xx r z)+(yy r z-j*xx r z))/2+2*Z r z=2*j*j:=by
 unfold yy Z xx Xf
 linear_combination -2*hj
lemma geom2 (r z j:K)(hj:j^2= -r):
 (1+((yy r z+j*xx r z)+(yy r z-j*xx r z))/2)^2-4*(Z r z)*(Z r z)=2*j*((yy r z+j*xx r z)-(yy r z-j*xx r z)):=by
 unfold yy Z xx Xf
 linear_combination (-4*(2+r*(1+2*z)))*hj
#print axioms wh_pair
#print axioms geom_norm
end AtlasD6GammaFrontGeometry