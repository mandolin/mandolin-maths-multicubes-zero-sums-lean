import D6GammaSplitZero
namespace AtlasD6GammaSplitSource
open AtlasD6GammaRawFirst AtlasD6GammaWeights AtlasD6GammaSplitBase AtlasD6GammaSplitZero
variable {K:Type*}[Field K][CharZero K]
def W (H0:K):K:=2*H0^2
def zz (H0 x j:K):K:= -W H0+j*j*(W H0+x)
def xx (H0 x j:K):K:=2*W H0-j*j*(W H0+2*x)
def yy (H0 x j:K):K:=W H0-2*j*j*x
def hp (H0 x j:K):K:=yy H0 x j+j*xx H0 x j
def hm (H0 x j:K):K:=yy H0 x j-j*xx H0 x j
def AA (H0 x j b c:K):K:=hp H0 x j*c*W H0-(zz H0 x j)^2-b*zz H0 x j*W H0
def DD (H0 x j b c:K):K:=3*hm H0 x j+4*(zz H0 x j-b*W H0)*c
def PP (H0 x j b c:K):K:= -4*c*(2*(zz H0 x j)^2+b*zz H0 x j*W H0-hp H0 x j*c*W H0)-3*hm H0 x j*(zz H0 x j+b*W H0)
def II (s H0 x j b c:K):K:=((s*j)^6-H0^6)*8*DD H0 x j b c-4*AA H0 x j b c*b*W H0*DD H0 x j b c+4*PP H0 x j b c*(AA H0 x j b c-b*b*(W H0)^2)
def HB (s H0 x j b c:K):K:=8*s*j*W H0*W H0*(DD H0 x j b c)^2
def rawSource (s H0 x j b c:K):Fin 7→K:=
 let H:=HB s H0 x j b c
 let D:=DD H0 x j b c
 let P:=PP H0 x j b c
 let I:=II s H0 x j b c
 ![H0*H,-H*H*s*s*j*j,
   H0^2*H*4*s*j*W H0*D*(b*W H0*D+P),
   H0^2*4*W H0*D*(b*W H0*D-P),
   H0^3*H*H*s*j*(-W H0*D^3-3*I),
   H0^3*H*(-W H0*D^3+3*I),H*s]
def sig (s H0 j:K):K:=s*j/H0
def tau (s H0:K):K:=s/H0
def z (H0 x j:K):K:=zz H0 x j/W H0
def h (H0 x j:K):K:=hp H0 x j/W H0
def k (H0 x j:K):K:=hm H0 x j/W H0
def a (H0 x j b c:K):K:=AA H0 x j b c/(W H0)^2
def dp (H0 x j b c:K):K:=DD H0 x j b c/(4*W H0)
def v (H0 x j b c:K):K:=PP H0 x j b c/(W H0*DD H0 x j b c)
def d0 (s H0 j:K):K:=((sig s H0 j)^6-1)/4
lemma split_curve (s H0 x j:K)(hx:x^3=2*(s^6-H0^6)):
 4*(zz H0 x j)^3+3*W H0*hp H0 x j*hm H0 x j=8*((s*j)^6-H0^6):=by
 unfold zz hp hm yy xx W
 linear_combination 4*j^6*hx
lemma curve_norm (s H0 x j:K)(hx:x^3=2*(s^6-H0^6))(hH:H0≠0):
 d0 s H0 j-(z H0 x j)^3=3*h H0 x j*k H0 x j/4:=by
 have H:=split_curve s H0 x j hx
 unfold d0 sig z h k W at *
 field_simp
 linear_combination -H
lemma geom1 (H0 x j:K)(hH:H0≠0):1+(h H0 x j+k H0 x j)/2+2*z H0 x j=2*j*j:=by
 unfold h k z hp hm yy xx zz W
 field_simp
 ring
lemma geom2 (H0 x j:K)(hH:H0≠0):
 (1+(h H0 x j+k H0 x j)/2)^2-4*z H0 x j*z H0 x j=2*j*(h H0 x j-k H0 x j):=by
 unfold h k z hp hm yy xx zz W
 field_simp
 ring
lemma a_norm (H0 x j b c:K)(hH:H0≠0):a H0 x j b c=h H0 x j*c-(z H0 x j)^2-b*z H0 x j:=by
 unfold a h z AA W
 field_simp
lemma dp_norm (H0 x j b c:K)(hH:H0≠0):dp H0 x j b c=3*k H0 x j/4+(z H0 x j-b)*c:=by
 unfold dp k z DD W
 field_simp
lemma v_norm (H0 x j b c:K)(hH:H0≠0)(hD:DD H0 x j b c≠0):
 dp H0 x j b c*v H0 x j b c= -c*(2*(z H0 x j)^2+b*z H0 x j-h H0 x j*c)-3*k H0 x j*(z H0 x j+b)/4:=by
 unfold dp v z h k PP W
 field_simp
lemma split_relQ (d a b z h k dp c:K)(ha:a=h*c-z*z-b*z)(hDP:dp=3*k/4+(z-b)*c)(hd:d=z^3+3*h*k/4):
 d-a*b+z*(a-b*b)=h*dp:=by rw [ha,hDP,hd];ring
lemma split_relP (d a b v z h k dp c:K)(ha:a=h*c-z*z-b*z)(hDP:dp=3*k/4+(z-b)*c)(hd:d=z^3+3*h*k/4)
 (hv:dp*v= -c*(2*z*z+b*z-h*c)-3*k*(z+b)/4):
 a*am a b v+d*(b+v)+z*A1 d a b v=0:=by
 unfold am A1
 rw [ha,hd]
 linear_combination h*hv-h*v*hDP
theorem normalized_split_zero (s H0 x j b c:K)(hx:x^3=2*(s^6-H0^6))
 (hH:H0≠0)(hs:sig s H0 j≠0)(hD:DD H0 x j b c≠0)
 (hh:h H0 x j≠0)(hA:A1 (d0 s H0 j) (a H0 x j b c) b (v H0 x j b c)≠0):
 rawFirst (1:K) (r (sig s H0 j)) (B b (v H0 x j b c)) (G (sig s H0 j) b (v H0 x j b c))
 (TT b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c))
 (UU (sig s H0 j) b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c))
 (tau s H0)=0:=by
 have hd:=curve_norm s H0 x j hx hH
 have hd':d0 s H0 j=(z H0 x j)^3+3*h H0 x j*k H0 x j/4:=by linear_combination hd
 have ha:=a_norm H0 x j b c hH
 have ha':a H0 x j b c=h H0 x j*c-z H0 x j*z H0 x j-b*z H0 x j:=by rw [ha,pow_two]
 have hDP:=dp_norm H0 x j b c hH
 have hv:=v_norm H0 x j b c hH hD
 have hv':dp H0 x j b c*v H0 x j b c= -c*(2*z H0 x j*z H0 x j+b*z H0 x j-h H0 x j*c)-3*k H0 x j*(z H0 x j+b)/4:=by rw [hv];ring
 have hz:dp H0 x j b c≠0:=by unfold dp;apply div_ne_zero hD;unfold W;exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hH))
 refine normalized_raw_zero (sig s H0 j) b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c) (z H0 x j) (h H0 x j) (k H0 x j) (tau s H0) j hs hz hh hA ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · unfold d0;ring
 · exact split_relP _ _ _ _ _ _ _ _ _ ha' hDP hd' hv'
 · exact split_relQ _ _ _ _ _ _ _ _ ha' hDP hd'
 · exact hd
 · unfold sig tau;ring
 · exact geom1 _ _ _ hH
 · exact geom2 _ _ _ hH
#print axioms split_curve
#print axioms normalized_split_zero
end AtlasD6GammaSplitSource
