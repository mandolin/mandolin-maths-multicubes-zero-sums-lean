import D6GammaSplitSource
namespace AtlasD6GammaSplitActualBridge
open AtlasD6GammaSplitSource AtlasD6GammaSplitBase AtlasD6GammaSplitZero AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
lemma W_ne (H0:K)(hH:H0≠0):W H0≠0:=by unfold W;exact mul_ne_zero (by norm_num) (pow_ne_zero _ hH)
lemma II_factor (s H0 x j b c:K)(hH:H0≠0)(hD:DD H0 x j b c≠0):
 II s H0 x j b c=4*(W H0)^3*DD H0 x j b c*A1 (d0 s H0 j) (a H0 x j b c) b (v H0 x j b c):=by
 have hw:=W_ne H0 hH
 unfold II A1 d0 sig a v
 field_simp
 unfold W
 ring
lemma T_normal (s H0 x j b c:K)(hH:H0≠0)(hD:DD H0 x j b c≠0):
 TT b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c) =
 (-W H0*(DD H0 x j b c)^3-3*II s H0 x j b c)/(8*(W H0)^2*(DD H0 x j b c)^2):=by
 have hw:=W_ne H0 hH
 rw [II_factor _ _ _ _ _ _ hH hD]
 unfold TT lp lm m dp
 field_simp
 ring
lemma U_normal (s H0 x j b c:K)(hH:H0≠0)(hs:sig s H0 j≠0)(hD:DD H0 x j b c≠0):
 UU (sig s H0 j) b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c) =
 (-W H0*(DD H0 x j b c)^3+3*II s H0 x j b c)/(8*(sig s H0 j)*(W H0)^2*(DD H0 x j b c)^2):=by
 have hw:=W_ne H0 hH
 rw [II_factor _ _ _ _ _ _ hH hD]
 unfold UU lp lm m dp
 field_simp
 ring
def L (s H0 x j b c:K):K:=H0*HB s H0 x j b c
lemma B_bridge (s H0 x j b c:K)(hH:H0≠0)(hD:DD H0 x j b c≠0):
 rawSource s H0 x j b c 2=(L s H0 x j b c)^2*B b (v H0 x j b c):=by
 have hw:=W_ne H0 hH
 unfold rawSource L B v HB
 change H0^2*(8*s*j*W H0*W H0*(DD H0 x j b c)^2)*4*s*j*W H0*DD H0 x j b c*(b*W H0*DD H0 x j b c+PP H0 x j b c)=_
 field_simp
 ring
lemma G_bridge (s H0 x j b c:K)(hH:H0≠0)(hs:s≠0)(hj:j≠0)(hD:DD H0 x j b c≠0):
 rawSource s H0 x j b c 3=(L s H0 x j b c)*G (sig s H0 j) b (v H0 x j b c):=by
 have hw:=W_ne H0 hH
 unfold rawSource L G sig v HB
 change H0^2*4*W H0*DD H0 x j b c*(b*W H0*DD H0 x j b c-PP H0 x j b c)=_
 field_simp
 ring
lemma T_bridge (s H0 x j b c:K)(hH:H0≠0)(hD:DD H0 x j b c≠0):
 rawSource s H0 x j b c 4=(L s H0 x j b c)^3*TT b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c):=by
 have hw:=W_ne H0 hH
 rw [T_normal _ _ _ _ _ _ hH hD]
 unfold rawSource L HB
 change H0^3*(8*s*j*W H0*W H0*(DD H0 x j b c)^2)*(8*s*j*W H0*W H0*(DD H0 x j b c)^2)*s*j*(-W H0*(DD H0 x j b c)^3-3*II s H0 x j b c)=_
 field_simp
lemma U_bridge (s H0 x j b c:K)(hH:H0≠0)(hs:s≠0)(hj:j≠0)(hD:DD H0 x j b c≠0):
 rawSource s H0 x j b c 5=(L s H0 x j b c)^2*UU (sig s H0 j) b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c):=by
 have hw:=W_ne H0 hH
 have hsig:sig s H0 j≠0:=by unfold sig;exact div_ne_zero (mul_ne_zero hs hj) hH
 rw [U_normal _ _ _ _ _ _ hH hsig hD]
 unfold rawSource L HB sig
 change H0^3*(8*s*j*W H0*W H0*(DD H0 x j b c)^2)*(-W H0*(DD H0 x j b c)^3+3*II s H0 x j b c)=_
 field_simp
lemma R_bridge (s H0 x j b c:K)(hH:H0≠0):
 rawSource s H0 x j b c 1=(L s H0 x j b c)^2*r (sig s H0 j):=by
 unfold rawSource L r sig
 change -HB s H0 x j b c*HB s H0 x j b c*s*s*j*j=_
 field_simp
lemma a2_bridge (s H0 x j b c:K)(hH:H0≠0):
 rawSource s H0 x j b c 6=L s H0 x j b c*tau s H0:=by
 unfold rawSource L tau
 change HB s H0 x j b c*s=_
 field_simp
theorem actual_split_field_zero (s H0 x j b c:K)(hx:x^3=2*(s^6-H0^6))
 (hH:H0≠0)(hs:sig s H0 j≠0)(hD:DD H0 x j b c≠0)
 (hh:h H0 x j≠0)(hA:A1 (d0 s H0 j) (a H0 x j b c) b (v H0 x j b c)≠0):
 rawFirst (rawSource s H0 x j b c 0) (rawSource s H0 x j b c 1) (rawSource s H0 x j b c 2) (rawSource s H0 x j b c 3) (rawSource s H0 x j b c 4) (rawSource s H0 x j b c 5) (rawSource s H0 x j b c 6)=0:=by
 have hs0:s≠0:=by intro hh;apply hs;unfold sig;rw [hh,zero_mul,zero_div]
 have hj:j≠0:=by intro hh;apply hs;unfold sig;rw [hh,mul_zero,zero_div]
 have h0:rawSource s H0 x j b c 0=L s H0 x j b c*(1:K):=by unfold rawSource L;change H0*HB s H0 x j b c=H0*HB s H0 x j b c*1;rw [mul_one]
 rw [h0,R_bridge _ _ _ _ _ _ hH,B_bridge _ _ _ _ _ _ hH hD,G_bridge _ _ _ _ _ _ hH hs0 hj hD,T_bridge _ _ _ _ _ _ hH hD,U_bridge _ _ _ _ _ _ hH hs0 hj hD,a2_bridge _ _ _ _ _ _ hH,rawFirst_weighted,normalized_split_zero _ _ _ _ _ _ hx hH hs hD hh hA]
 funext i;simp
#print axioms actual_split_field_zero
end AtlasD6GammaSplitActualBridge
