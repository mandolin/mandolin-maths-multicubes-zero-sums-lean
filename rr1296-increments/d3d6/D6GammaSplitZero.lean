import D6GammaSplitBase
namespace AtlasD6GammaSplitZero
open AtlasD6GammaSplitBase AtlasD6GammaRawFirst AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
def lp (dp:K):K:= -dp
def lm (b v a d0 dp:K):K:= -m b v a d0/dp
def TT (b v a d0 dp:K):K:=(lp dp+lm b v a d0 dp)/2
def UU (sig b v a d0 dp:K):K:=(lp dp-lm b v a d0 dp)/(2*sig)
lemma m_actual (sig b v a d0 dp:K)(hs:sig≠0)(hDP:dp≠0):
 TT b v a d0 dp*TT b v a d0 dp+r sig*UU sig b v a d0 dp*UU sig b v a d0 dp=m b v a d0:=by
 unfold TT UU lp lm r
 field_simp
 ring
lemma lm_u (sig b v a d0 dp z h:K)(hs:sig≠0)(hDP:dp≠0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hQ:d0-a*b+z*(a-b*b)=h*dp):
 lm b v a d0 dp*(sig*u0 sig b v a d0-u1 sig b v a d0)= -sig*e sig b v a d0*h:=by
 rw [split_u_minus _ _ _ _ _ hs,show -sig*e sig b v a d0*h= -(sig*e sig b v a d0)*h by ring,split_e _ _ _ _ _ hs,np_identity _ _ _ _ _ _ _ hP hQ]
 unfold lm m
 field_simp
 ring
lemma lp_u (sig b v a d0 dp z h k:K)(hs:sig≠0)(hh:h≠0)(h1:A1 d0 a b v≠0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hQ:d0-a*b+z*(a-b*b)=h*dp)(hd:d0-z^3=3*h*k/4):
 lp dp*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k:=by
 rw [split_u_plus _ _ _ _ _ hs,show -sig*e sig b v a d0*k= -(sig*e sig b v a d0)*k by ring,split_e _ _ _ _ _ hs]
 have hn:=nm_identity d0 a b v z h k dp hP hQ hd hh h1
 unfold lp m
 linear_combination -1728*(v-b)^3*hn
lemma q_X (sig b v a d0 dp h k:K)(hs:sig≠0)
 (hminus:lm b v a d0 dp*(sig*u0 sig b v a d0-u1 sig b v a d0)= -sig*e sig b v a d0*h)
 (hplus:lp dp*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k):
 let T:=TT b v a d0 dp
 let U:=UU sig b v a d0 dp
 let q:=T*u0 sig b v a d0+U*u1 sig b v a d0
 let X:=r sig*U*u0 sig b v a d0-T*u1 sig b v a d0
 q= -(h+k)/2*e sig b v a d0 ∧ X= -sig*(h-k)*e sig b v a d0/2:=by
 dsimp only
 constructor
 · apply mul_left_cancel₀ hs
   have hlin:sig*(TT b v a d0 dp*u0 sig b v a d0+UU sig b v a d0 dp*u1 sig b v a d0)=
     (lm b v a d0 dp*(sig*u0 sig b v a d0-u1 sig b v a d0)+lp dp*(sig*u0 sig b v a d0+u1 sig b v a d0))/2:=by
      unfold TT UU
      field_simp
      ring
   rw [hlin,hminus,hplus]
   ring
 · have hlin:r sig*UU sig b v a d0 dp*u0 sig b v a d0-TT b v a d0 dp*u1 sig b v a d0=
     (lm b v a d0 dp*(sig*u0 sig b v a d0-u1 sig b v a d0)-lp dp*(sig*u0 sig b v a d0+u1 sig b v a d0))/2:=by
      unfold TT UU r
      field_simp
      ring
   rw [hlin,hminus,hplus]
   ring
lemma w4 (sig b v a d0 z:K)(hs:sig≠0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0):
 -2*m b v a d0*(24*G sig b v)*K0 sig b v a d0=2*z*e sig b v a d0:=by
 rw [split_K _ _ _ _ _ _ hs hP]
 unfold e r G
 field_simp
 ring
theorem normalized_stage (sig b v a d0 dp z h k tau:K)
 (hs:sig≠0)(hDP:dp≠0)(hh:h≠0)(h1:A1 d0 a b v≠0)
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
 have hp1:=lp_u sig b v a d0 dp z h k hs hh h1 hP hQ hD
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
theorem normalized_raw_zero (sig b v a d0 dp z h k tau j:K)
 (hs:sig≠0)(hDP:dp≠0)(hh:h≠0)(h1:A1 d0 a b v≠0)
 (hSig:sig^6-1=4*d0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
 (hQ:d0-a*b+z*(a-b*b)=h*dp)(hD:d0-z^3=3*h*k/4)
 (hSigma:sig=tau*j)
 (hGeom1:1+(h+k)/2+2*z=2*j*j)
 (hGeom2:(1+(h+k)/2)^2-4*z*z=2*j*(h-k)):
 rawFirst (1:K) (r sig) (B b v) (G sig b v) (TT b v a d0 dp) (UU sig b v a d0 dp) tau=0:=by
 rw [rawStage_end,normalized_stage sig b v a d0 dp z h k tau hs hDP hh h1 hSig hP hQ hD]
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
#print axioms normalized_raw_zero
end AtlasD6GammaSplitZero
