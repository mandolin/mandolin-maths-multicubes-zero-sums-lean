import D6GammaJoint
namespace AtlasD6GammaSplitBase
open AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
def cnorm (d a b c:K):K:=a^3+d*b^3+d^2*c^3-3*d*a*b*c
lemma cnorm_mul (d a b c u v w:K):
 cnorm d (a*u+d*(b*w+c*v)) (a*v+b*u+d*c*w) (a*w+b*v+c*u)=cnorm d a b c*cnorm d u v w:=by unfold cnorm;ring
def A1 (d a b v:K):K:=d-a*b+v*(a-b*b)
def am (a b v:K):K:= -a-b*v
lemma np_identity (d a b v z h dp:K)
 (hP:a*am a b v+d*(b+v)+z*A1 d a b v=0)
 (hQ:d-a*b+z*(a-b*b)=h*dp):
 cnorm d a b 1=A1 d a b v*h*dp:=by
 unfold cnorm am A1 at *
 linear_combination (b*b-a)*hP+(d-a*b+v*(a-b*b))*hQ
lemma norm_product (d a b v z:K)
 (hP:a*am a b v+d*(b+v)+z*A1 d a b v=0):
 cnorm d a b 1*cnorm d (am a b v) v 1=(A1 d a b v)^3*(d-z^3):=by
 have h:=cnorm_mul d a b 1 (am a b v) v 1
 have h0:a*am a b v+d*(b*1+1*v)= -z*A1 d a b v:=by
  simp only [mul_one,one_mul]
  linear_combination hP
 have h1:a*v+b*am a b v+d*1*1=A1 d a b v:=by unfold am A1;ring
 have h2:a*1+b*v+1*am a b v=0:=by unfold am;ring
 rw [h0,h1,h2] at h
 rw [←h]
 unfold cnorm
 ring
lemma nm_identity (d a b v z h k dp:K)
 (hP:a*am a b v+d*(b+v)+z*A1 d a b v=0)
 (hQ:d-a*b+z*(a-b*b)=h*dp)
 (hd:d-z^3=3*h*k/4)
 (hh:h≠0)(h1:A1 d a b v≠0):
 dp*cnorm d (am a b v) v 1=3*(A1 d a b v)^2*k/4:=by
 have hprod:=norm_product d a b v z hP
 rw [np_identity _ _ _ _ _ _ _ hP hQ,hd] at hprod
 apply mul_left_cancel₀ (mul_ne_zero h1 hh)
 linear_combination hprod
section
variable (sig b v a d0:K)
def r:K:= -sig^2
def B:K:=(b+v)/2
def G:K:=(b-v)/(2*sig)
def m:K:=3*A1 d0 a b v/4
def d:K:=4*d0
def aN:K:=nA (B b v) (G sig b v) (r sig)
def fN:K:=nF (B b v) (G sig b v) (r sig) (m b v a d0) (d d0)
def u0:K:=nU0 (r sig) (B b v) (G sig b v) (d d0) (aN sig b v) (fN sig b v a d0)
def u1:K:=nU1 (r sig) (B b v) (G sig b v) (d d0) (aN sig b v) (fN sig b v a d0)
def e:K:=18432*m b v a d0*m b v a d0*r sig*(G sig b v)^3
def K0:K:=nK (r sig) (B b v) (G sig b v) (d d0) (aN sig b v) (fN sig b v a d0)
lemma split_u_minus (hs:sig≠0):
 sig*u0 sig b v a d0-u1 sig b v a d0=1728*(v-b)^3*cnorm d0 a b 1:=by
 unfold u0 u1 nU0 nU1 aN fN nA nF r B G m d A1 cnorm
 field_simp
 ring
lemma split_u_plus (hs:sig≠0):
 sig*u0 sig b v a d0+u1 sig b v a d0=1728*(v-b)^3*cnorm d0 (am a b v) v 1:=by
 unfold u0 u1 nU0 nU1 aN fN nA nF r B G m d A1 cnorm am
 field_simp
 ring
lemma split_e (hs:sig≠0):
 sig*e sig b v a d0=2304*(v-b)^3*(m b v a d0)^2:=by
 unfold e r G
 field_simp
 ring
lemma split_K (z:K)(hs:sig≠0)(hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0):
 K0 sig b v a d0=192*(b-v)^2*z*m b v a d0:=by
 have h:K0 sig b v a d0= -144*(b-v)^2*(a*am a b v+d0*(b+v)):=by
   unfold K0 nK aN fN nA nF B G r m d A1 am
   field_simp
   ring
 rw [h]
 unfold m
 linear_combination -(144*(b-v)^2)*hP
end
#print axioms split_u_minus
#print axioms split_u_plus
#print axioms split_K
#print axioms nm_identity
end AtlasD6GammaSplitBase
