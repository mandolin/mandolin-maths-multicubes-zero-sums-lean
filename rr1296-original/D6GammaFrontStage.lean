import D6GammaFrontNorm
namespace AtlasD6GammaFrontStage
open AtlasD6GammaRawFirst AtlasD6GammaSplitBase AtlasD6GammaSplitZero AtlasD6GammaWeights
variable {K:Type*}[Field K][CharZero K]
theorem front_stage (sig b v a d0 T U z h k tau:K)
 (hs:sig≠0)
 (hm:T*T+r sig*U*U=m b v a d0)
 (hm1:(T-sig*U)*(sig*u0 sig b v a d0-u1 sig b v a d0)= -sig*e sig b v a d0*h)
 (hp1:(T+sig*U)*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k)
 (hSig:sig^6-1=4*d0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)
:
 let y:=(h+k)/2
 let E:=e sig b v a d0
 let R:=r sig
 let p:=R^2*E-sig*(h-k)*E/2
 rawStage (1:K) R (B b v) (G sig b v) T U tau=
 (![p,0,-p,0,0],![0,(1+y)*E,2*R*E,(1-y)*E,2*z*E],![1,tau,-1,0,-tau]):=by
 let R:=r sig
 let E:=e sig b v a d0
 have hd: -(R^3+(1:K)^6)=d d0:=by
  unfold R r d
  linear_combination hSig
 have hq:T*u0 sig b v a d0+U*u1 sig b v a d0= -(h+k)/2*E:=by
  apply mul_left_cancel₀ hs
  linear_combination (hm1+hp1)/2
 have hX:R*U*u0 sig b v a d0-T*u1 sig b v a d0= -sig*(h-k)*E/2:=by
  unfold R r E
  linear_combination (hm1-hp1)/2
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
theorem front_raw (sig b v a d0 T U z h k tau j:K)
 (hs:sig≠0)
 (hm:T*T+r sig*U*U=m b v a d0)
 (hm1:(T-sig*U)*(sig*u0 sig b v a d0-u1 sig b v a d0)= -sig*e sig b v a d0*h)
 (hp1:(T+sig*U)*(sig*u0 sig b v a d0+u1 sig b v a d0)= -sig*e sig b v a d0*k)
 (hSig:sig^6-1=4*d0)
 (hP:a*am a b v+d0*(b+v)+z*A1 d0 a b v=0)

 (hSigma:sig=tau*j)
 (hGeom1:1+(h+k)/2+2*z=2*j*j)
 (hGeom2:(1+(h+k)/2)^2-4*z*z=2*j*(h-k)):
 rawFirst (1:K) (r sig) (B b v) (G sig b v) T U tau=0:=by
 rw [rawStage_end,front_stage sig b v a d0 T U z h k tau hs hm hm1 hp1 hSig hP]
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

#print axioms front_raw
end AtlasD6GammaFrontStage