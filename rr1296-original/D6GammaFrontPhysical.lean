import D6GammaFrontTransport
namespace AtlasD6GammaFrontPhysical
open AtlasD6GammaFrontGeometry AtlasD6GammaFrontCubic AtlasD6GammaFrontTransport
variable {K:Type*}[Field K][CharZero K]
def W (H:K):K:=2*H^2
def z0 (H x:K):K:=x/W H
def Q0 (H x C:K):K:=27*(W H+x)^2+72*W H*(W H+2*x)*C+72*W H*(W H+x)*C*C-16*(W H)^2*C^4
def aa (H L:K):K:=36*W H*L*L
def DD (H x C:K):K:=12*Q0 H x C
def rh (H L:K):K:=12*W H*aa H L
def rr (H x C L:K):K:=DD H x C*rh H L
def r0 (H x C L:K):K:=rh H L/DD H x C
def dd (s H x C L:K):K:= -432*((Q0 H x C)^3+(2*aa H L)^3*s^6)
def XX (H x C L:K):K:=2*DD H x C+12*aa H L*(W H+2*x)
def YY (H x C L:K):K:=DD H x C+24*aa H L*x
def ZZ (H x C L:K):K:= -DD H x C-12*aa H L*(W H+x)
def BH (H x C L:K):K:= -6*Q0 H x C-4*W H*aa H L*C*C+3*aa H L*(W H+x)
def FF (H x C L:K):K:=18*aa H L*(W H+2*x)+(DD H x C+24*aa H L*(W H+x))*C-ZZ H x C L*L
lemma W_ne (H:K)(hH:H≠0):W H≠0:=by unfold W;exact mul_ne_zero (by norm_num) (pow_ne_zero _ hH)
lemma Q_norm (H x C:K)(hH:H≠0):
 Q0 H x C=9*(W H)^2*Q (z0 H x) C:=by
 have hw:=W_ne H hH
 unfold Q0 Q z0
 field_simp
 ring
lemma L_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 L^2=r0 H x C L*Q (z0 H x) C/4:=by
 have hw:=W_ne H hH
 have hQ:=Q_norm H x C hH
 have hq:Q0 H x C≠0:=by intro he;apply hD;unfold DD;rw [he,mul_zero]
 unfold r0 rh aa DD
 field_simp
 linear_combination 4*L^2*hQ
lemma cube_scale (s H x:K)(hH:H≠0)(hx:x^3=2*(s^6-H^6)):
 (s/H)^6=1+4*(z0 H x)^3:=by
 unfold z0 W
 field_simp
 linear_combination -4*hx
lemma dd_norm (s H x C L:K)(hH:H≠0)(hD:DD H x C≠0)(hx:x^3=2*(s^6-H^6)):
 dd s H x C L=(DD H x C)^3*d0 (r0 H x C L) (z0 H x):=by
 have hQ:Q0 H x C≠0:=by intro he;apply hD;unfold DD;rw [he,mul_zero]
 have hh:=cube_scale s H x hH hx
 unfold dd d0 r0 rh DD
 have hs:s^6=H^6*(1+4*(z0 H x)^3):=by field_simp at hh;linear_combination hh
 rw [hs]
 field_simp
 unfold W
 ring
lemma ZZ_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 ZZ H x C L/DD H x C=Z (r0 H x C L) (z0 H x):=by
 have hw:=W_ne H hH
 unfold ZZ Z r0 rh z0;field_simp <;> ring
lemma XX_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 XX H x C L/DD H x C=xx (r0 H x C L) (z0 H x):=by
 have hw:=W_ne H hH
 unfold XX AtlasD6GammaFrontGeometry.xx Xf r0 rh z0;field_simp <;> ring
lemma YY_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 YY H x C L/DD H x C=yy (r0 H x C L) (z0 H x):=by
 have hw:=W_ne H hH
 unfold YY AtlasD6GammaFrontGeometry.yy r0 rh z0;field_simp <;> ring
lemma BH_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 2*BH H x C L/DD H x C=B0 (r0 H x C L) (z0 H x) C:=by
 have hw:=W_ne H hH
 have hQ:Q0 H x C≠0:=by intro he;apply hD;unfold DD;rw [he,mul_zero]
 unfold BH B0 Z r0 rh z0 DD;field_simp <;> ring
lemma FF_norm (H x C L:K)(hH:H≠0)(hD:DD H x C≠0):
 FF H x C L/DD H x C=ff (r0 H x C L) (z0 H x) C L:=by
 have hw:=W_ne H hH
 unfold FF ff Xf yf Z ZZ r0 rh z0;field_simp <;> ring
#print axioms L_norm
#print axioms dd_norm
#print axioms FF_norm
end AtlasD6GammaFrontPhysical