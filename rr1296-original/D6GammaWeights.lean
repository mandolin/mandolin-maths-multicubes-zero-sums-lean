import D6GammaExpression
namespace AtlasD6GammaWeights
open AtlasD6GammaRawFirst Finset
variable {K:Type*}[CommRing K]
lemma a_scale (s R B G:K):nA (s^2*B) (s*G) (s^2*R)=s^5*nA B G R:=by unfold nA;ring
lemma f_scale (s R B G m d:K):nF (s^2*B) (s*G) (s^2*R) (s^6*m) (s^6*d)=s^6*nF B G R m d:=by unfold nF;ring
lemma u0_scale (s R B G d a f:K):nU0 (s^2*R) (s^2*B) (s*G) (s^6*d) (s^5*a) (s^6*f)=s^17*nU0 R B G d a f:=by unfold nU0;ring
lemma u1_scale (s R B G d a f:K):nU1 (s^2*R) (s^2*B) (s*G) (s^6*d) (s^5*a) (s^6*f)=s^18*nU1 R B G d a f:=by unfold nU1;ring
lemma k_scale (s R B G d a f:K):nK (s^2*R) (s^2*B) (s*G) (s^6*d) (s^5*a) (s^6*f)=s^12*nK R B G d a f:=by unfold nK;ring
lemma pol_scale (s t:K)(x y:Fin 5→K):
 polar (fun i=>s*x i) (fun i=>t*y i)=s^2*t*polar x y:=by
 unfold polar
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 ring
lemma cr_scale (s t u:K)(x y z:Fin 5→K):
 cross (fun i=>s*x i) (fun i=>t*y i) (fun i=>u*z i)=s*t*u*cross x y z:=by
 unfold cross
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 ring
def rawStage (H R B G T U a2:K): (Fin 5→K)×(Fin 5→K)×(Fin 5→K):=
 let d:= -(R^3+H^6)
 let m:=T*T+R*U*U
 let a:=nA B G R
 let f:=nF B G R m d
 let u0:=nU0 R B G d a f
 let u1:=nU1 R B G d a f
 let e:=18432*m*m*R*G^3
 let p:=H*(R*(R*e)+R*U*u0-T*u1)
 let q:=T*u0+U*u1
 let v:Fin 5→K:=![p,0,-p,0,0]
 let w:Fin 5→K:=![0,H^3*e-q,2*H*(R*e),H^3*e+q,-2*H*m*(24*G)*(nK R B G d a f)]
 let a0:Fin 5→K:=![H,a2,-H,0,-a2]
 (v,w,a0)
lemma rawStage_scale (s H R B G T U a2:K):
 let x:=rawStage H R B G T U a2
 let y:=rawStage (s*H) (s^2*R) (s^2*B) (s*G) (s^3*T) (s^2*U) (s*a2)
 y.1=(fun i=>s^22*x.1 i) ∧ y.2.1=(fun i=>s^20*x.2.1 i) ∧ y.2.2=(fun i=>s*x.2.2 i):=by
 dsimp only
 let m:=T*T+R*U*U
 let d:= -(R^3+H^6)
 have hm:(s^3*T)*(s^3*T)+(s^2*R)*(s^2*U)*(s^2*U)=s^6*m:=by unfold m;ring
 have hd: -((s^2*R)^3+(s*H)^6)=s^6*d:=by unfold d;ring
 unfold rawStage
 dsimp only
 rw [hm,hd,a_scale,f_scale,u0_scale,u1_scale,k_scale]
 dsimp only [m,d]
 refine ⟨?_,?_,?_⟩
 · funext i; fin_cases i <;> simp <;> ring
 · funext i; fin_cases i <;> simp <;> ring
 · funext i; fin_cases i <;> simp <;> ring
def stageEnd (R:K)(x:(Fin 5→K)×(Fin 5→K)×(Fin 5→K)):Fin 5→K:=
 fun i=>polar x.2.2 x.2.1*(x.1 i+R*x.2.1 i)-(2*cross x.1 x.2.1 x.2.2+R*polar x.2.1 x.2.2)*x.2.2 i
lemma rawStage_end (H R B G T U a2:K):rawFirst H R B G T U a2=stageEnd R (rawStage H R B G T U a2):=rfl
theorem rawFirst_weighted (s H R B G T U a2:K):
 rawFirst (s*H) (s^2*R) (s^2*B) (s*G) (s^3*T) (s^2*U) (s*a2)
 =fun i=>s^44*rawFirst H R B G T U a2 i:=by
 simp only [rawStage_end]
 let x:=rawStage H R B G T U a2
 let y:=rawStage (s*H) (s^2*R) (s^2*B) (s*G) (s^3*T) (s^2*U) (s*a2)
 obtain ⟨hv,hw,ha⟩:=rawStage_scale s H R B G T U a2
 change y.1=(fun i=>s^22*x.1 i) at hv
 change y.2.1=(fun i=>s^20*x.2.1 i) at hw
 change y.2.2=(fun i=>s*x.2.2 i) at ha
 change stageEnd (s^2*R) y=fun i=>s^44*stageEnd R x i
 unfold stageEnd
 rw [hv,hw,ha,pol_scale,cr_scale,pol_scale]
 funext i
 ring
#print axioms rawFirst_weighted
end AtlasD6GammaWeights
