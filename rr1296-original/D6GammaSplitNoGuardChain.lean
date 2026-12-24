import D6GammaSplitNoGuard
namespace AtlasD6GammaSplitNoGuardChain
open AtlasD6GammaSplitSource AtlasD6GammaSplitBase AtlasD6GammaSplitZero AtlasD6GammaRawFirst AtlasD6GammaWeights AtlasD6GammaSplitActualBridge AtlasD6GammaSplitNoGuard
variable {K:Type*}[Field K][CharZero K]
theorem stage_noguard (sig b v a d0 dp z h k tau:K)
 (hs:sig≠0)(hDP:dp≠0)(hn:dp*cnorm d0 (am a b v) v 1=3*(A1 d0 a b v)^2*k/4)
 (hSig:sig^6-1=4*d0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hQ:d0-a*b+z*(a-b*b)=h*dp)(hD:d0-z^3=3*h*k/4):
 let y:=(h+k)/2
 let E:=e sig b v a d0
 let R:=r sig
 let p:=R^2*E-sig*(h-k)*E/2
 rawStage (1:K) R (B b v) (G sig b v) (TT b v a d0 dp) (UU sig b v a d0 dp) tau=
 (![p,0,-p,0,0],![0,(1+y)*E,2*R*E,(1-y)*E,2*z*E],![1,tau,-1,0,-tau]):=by
 let R:=r sig
 let T:=TT b v a d0 dp
 let U:=UU sig b v a d0 dp
 let E:=e sig b v a d0
 have hm:T*T+R*U*U=m b v a d0:=m_actual sig b v a d0 dp hs hDP
 have hd: -(R^3+(1:K)^6)=d d0:=by
  unfold R r d
  linear_combination hSig
 have hm1:=lm_u sig b v a d0 dp z h hs hDP hP hQ
 have hp1:lp dp*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k:=by
  rw [split_u_plus _ _ _ _ _ hs,show -sig*e sig b v a d0*k= -(sig*e sig b v a d0)*k by ring,split_e _ _ _ _ _ hs]
  unfold lp m
  linear_combination -1728*(v-b)^3*hn
 obtain ⟨hq,hX⟩:=q_X sig b v a d0 dp h k hs hm1 hp1
 have hq':T*u0 sig b v a d0+U*u1 sig b v a d0= -(h+k)/2*E:=hq
 have hX':R*U*u0 sig b v a d0-T*u1 sig b v a d0= -sig*(h-k)*E/2:=hX
 change rawStage (1:K) R (B b v) (G sig b v) T U tau=_
 unfold rawStage
 dsimp only
 rw [hd,hm]
 change (![1*(R*(R*E)+R*U*u0 sig b v a d0-T*u1 sig b v a d0),0,-(1*(R*(R*E)+R*U*u0 sig b v a d0-T*u1 sig b v a d0)),0,0],
 ![0,1^3*E-(T*u0 sig b v a d0+U*u1 sig b v a d0),2*1*(R*E),1^3*E+(T*u0 sig b v a d0+U*u1 sig b v a d0),-2*1*m b v a d0*(24*G sig b v)*K0 sig b v a d0],![1,tau,-1,0,-tau])=_
 have hp:R*(R*E)+R*U*u0 sig b v a d0-T*u1 sig b v a d0=R^2*E-sig*(h-k)*E/2:=by
  linear_combination hX'
 rw [hp,hq']
 have hw:=w4 sig b v a d0 z hs hP
 simp only [one_mul,one_pow,mul_one]
 change (_,![0,E-(-(h+k)/2*E),2*(R*E),E+(-(h+k)/2*E),-2*m b v a d0*(24*G sig b v)*K0 sig b v a d0],_)=_
 rw [hw]
 congr 2 <;> funext i <;> fin_cases i <;> simp <;> ring
theorem raw_noguard (sig b v a d0 dp z h k tau j:K)
 (hs:sig≠0)(hDP:dp≠0)(hn:dp*cnorm d0 (am a b v) v 1=3*(A1 d0 a b v)^2*k/4)
 (hSig:sig^6-1=4*d0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hQ:d0-a*b+z*(a-b*b)=h*dp)(hD:d0-z^3=3*h*k/4)
 (hSigma:sig=tau*j)
 (hGeom1:1+(h+k)/2+2*z=2*j*j)
 (hGeom2:(1+(h+k)/2)^2-4*z*z=2*j*(h-k)):
 rawFirst (1:K) (r sig) (B b v) (G sig b v) (TT b v a d0 dp) (UU sig b v a d0 dp) tau=0:=by
 rw [rawStage_end,stage_noguard sig b v a d0 dp z h k tau hs hDP hn hSig hP hQ hD]
 let y:=(h+k)/2
 let E:=e sig b v a d0
 let R:=r sig
 let p:=R^2*E-sig*(h-k)*E/2
 let V:Fin 5→K:=![p,0,-p,0,0]
 let W:Fin 5→K:=![0,(1+y)*E,2*R*E,(1-y)*E,2*z*E]
 let A:Fin 5→K:=![1,tau,-1,0,-tau]
 have hd:polar A W=0:=by
  simp [polar,A,W,Fin.sum_univ_succ,y,R,r]
  rw [hSigma]
  linear_combination tau^2*E*hGeom1
 have hh':2*cross V W A+R*polar W A=0:=by
  simp [cross,polar,V,W,A,Fin.sum_univ_succ,p,y]
  rw [hSigma]
  linear_combination (R*tau*E^2)*hGeom2
 change (fun i=>polar A W*(V i+R*W i)-(2*cross V W A+R*polar W A)*A i)=0
 rw [hd,hh']
 funext i;simp
theorem normalized_split_noguard (s H0 x j b c:K)(hx:x^3=2*(s^6-H0^6))
 (hH:H0≠0)(hs:sig s H0 j≠0)(hD:DD H0 x j b c≠0):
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
 have hn:=nm_source _ _ _ _ _ _ _ _ _ ha' hDP hd' hv' hz
 refine raw_noguard (sig s H0 j) b (v H0 x j b c) (a H0 x j b c) (d0 s H0 j) (dp H0 x j b c) (z H0 x j) (h H0 x j) (k H0 x j) (tau s H0) j hs hz hn ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · unfold d0;ring
 · exact split_relP _ _ _ _ _ _ _ _ _ ha' hDP hd' hv'
 · exact split_relQ _ _ _ _ _ _ _ _ ha' hDP hd'
 · exact hd
 · unfold sig tau;ring
 · exact geom1 _ _ _ hH
 · exact geom2 _ _ _ hH
theorem actual_split_noguard (s H0 x j b c:K)(hx:x^3=2*(s^6-H0^6))
 (hH:H0≠0)(hs:sig s H0 j≠0)(hD:DD H0 x j b c≠0):
 rawFirst (rawSource s H0 x j b c 0) (rawSource s H0 x j b c 1) (rawSource s H0 x j b c 2) (rawSource s H0 x j b c 3) (rawSource s H0 x j b c 4) (rawSource s H0 x j b c 5) (rawSource s H0 x j b c 6)=0:=by
 have hs0:s≠0:=by intro hh;apply hs;unfold sig;rw [hh,zero_mul,zero_div]
 have hj:j≠0:=by intro hh;apply hs;unfold sig;rw [hh,mul_zero,zero_div]
 have h0:rawSource s H0 x j b c 0=L s H0 x j b c*(1:K):=by unfold rawSource L;change H0*HB s H0 x j b c=H0*HB s H0 x j b c*1;rw [mul_one]
 rw [h0,R_bridge _ _ _ _ _ _ hH,B_bridge _ _ _ _ _ _ hH hD,G_bridge _ _ _ _ _ _ hH hs0 hj hD,T_bridge _ _ _ _ _ _ hH hD,U_bridge _ _ _ _ _ _ hH hs0 hj hD,a2_bridge _ _ _ _ _ _ hH,rawFirst_weighted,normalized_split_noguard _ _ _ _ _ _ hx hH hs hD]
 funext i;simp

#print axioms actual_split_noguard
end AtlasD6GammaSplitNoGuardChain