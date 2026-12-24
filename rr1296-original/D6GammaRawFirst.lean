import D6CleanActualIntStart
namespace AtlasD6GammaRawFirst
open Finset
variable {K:Type*}[CommRing K]
def nA (B G R:K):K:= -12*G*(B^2+R*G^2)
def nF (B G R m d:K):K:=16*m-3*d+12*B*(B^2+R*G^2)
def nU0 (R B G d a f:K):K:=
 R*a^3-3*a*f*f+3456*d*R*G^3*(B^3-3*R*B*G*G)+864*d*d*R*G^3-432*d*R*G*G*(a*B-f*G)
def nU1 (R B G d a f:K):K:=
 3*R*a*a*f-f^3+3456*d*R*R*G^3*(3*B*B*G-R*G^3)-432*d*R*G*G*(R*a*G+f*B)
def nK (R B G d a f:K):K:=R*a*a+f*f+288*B*d*R*G*G
set_option maxHeartbeats 500000 in
theorem norm_exact (R B G d m:K):
 let a:=nA B G R
 let f:=nF B G R m d
 R*(nU0 R B G d a f)^2+(nU1 R B G d a f)^2=(nK R B G d a f)^3+113246208*R^3*G^6*d*m^3 :=by
 dsimp [nA,nF,nU0,nU1,nK]
 ring
def sumCube (x:Fin 5→K):K:=∑i,x i^3
def polar (x y:Fin 5→K):K:=∑i,x i^2*y i
def cross (x y z:Fin 5→K):K:=∑i,x i*y i*z i
lemma three_mix (x y:Fin 5→K)(a b:K):
 sumCube (fun i=>a*x i+b*y i)=a^3*sumCube x+b^3*sumCube y+3*a*a*b*polar x y+3*a*b*b*polar y x:=by
 simp only [sumCube,polar,Fin.sum_univ_succ,Fin.sum_univ_zero]
 ring
lemma vh_cube (H R T U G m d a f e u0 u1:K)
 (hm:m=T*T+R*U*U)
 (he:e=18432*m*m*R*G^3)
 (hd:d= -(R^3+H^6))
 (hn:R*u0^2+u1^2=(nK R a G d (nA a G R) f)^3+113246208*R^3*G^6*d*m^3):
 let X:=R*U*u0-T*u1
 let Y:=T*u0+U*u1
 let K0:=nK R a G d (nA a G R) f
 sumCube (![H*(R^2*e+X),R*(H^3*e-Y),H*(R^2*e-X),R*(H^3*e+Y),-2*R*H*m*(24*G)*K0])=0:=by
 dsimp only
 have hXY:(R*U*u0-T*u1)^2+R*(T*u0+U*u1)^2=m*(R*u0^2+u1^2):=by rw[hm];ring
 have hfactor:sumCube (![H*(R^2*e+(R*U*u0-T*u1)),R*(H^3*e-(T*u0+U*u1)),H*(R^2*e-(R*U*u0-T*u1)),R*(H^3*e+(T*u0+U*u1)),-2*R*H*m*(24*G)*(nK R a G d (nA a G R) f)])=
 2*R^2*H^3*e*(-R*d*e^2+3*((R*U*u0-T*u1)^2+R*(T*u0+U*u1)^2)) -8*R^3*H^3*m^3*(24*G)^3*(nK R a G d (nA a G R) f)^3 :=by
  rw [hd]
  simp only [sumCube,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring
 rw [hfactor,hXY,hn,he]
 ring
def rawFirst (H R B G T U a2:K):Fin 5→K:=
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
 let d1:=polar a0 w
 let h1:=2*cross v w a0
 let h2:=polar w a0
 fun i=>d1*(v i+R*w i)-(h1+R*h2)*a0 i
lemma secant_raw (H R a2 p x1 x2 x3 x4:K)
 (h:sumCube (![p,R*x1,-p+R*x2,R*x3,R*x4])=0):
 let v:Fin 5→K:=![p,0,-p,0,0]
 let w:Fin 5→K:=![0,x1,x2,x3,x4]
 let a0:Fin 5→K:=![H,a2,-H,0,-a2]
 let d1:=polar a0 w
 let h1:=2*cross v w a0
 let h2:=polar w a0
 sumCube (fun i=>d1*(v i+R*w i)-(h1+R*h2)*a0 i)=0:=by
 dsimp only
 let v:Fin 5→K:=![p,0,-p,0,0]
 let w:Fin 5→K:=![0,x1,x2,x3,x4]
 let a0:Fin 5→K:=![H,a2,-H,0,-a2]
 let z:=fun i=>v i+R*w i
 let d1:=polar a0 w
 let c:=2*cross v w a0+R*polar w a0
 have hz:sumCube z=0:=by
  have hZ:z=![p,R*x1,-p+R*x2,R*x3,R*x4]:=by
   funext i;fin_cases i <;> simp [z,v,w]
  rw [hZ,h]
 have ha:sumCube a0=0:=by simp [sumCube,a0,Fin.sum_univ_succ];ring
 have hp1:polar z a0=R*c:=by simp [polar,c,cross,z,v,w,a0,Fin.sum_univ_succ];ring
 have hp2:polar a0 z=R*d1:=by simp [polar,d1,z,v,w,a0,Fin.sum_univ_succ];ring
 change sumCube (fun i=>d1*z i-c*a0 i)=0
 simp only [sub_eq_add_neg,←neg_mul]
 rw [three_mix,hz,ha,hp1,hp2]
 ring
theorem rawFirst_cube (H R B G T U a2:K):sumCube (rawFirst H R B G T U a2)=0:=by
 let d:= -(R^3+H^6)
 let m:=T*T+R*U*U
 let a:=nA B G R
 let f:=nF B G R m d
 let u0:=nU0 R B G d a f
 let u1:=nU1 R B G d a f
 let e:=18432*m*m*R*G^3
 let p:=H*(R*(R*e)+R*U*u0-T*u1)
 let q:=T*u0+U*u1
 let K0:=nK R B G d a f
 let x1:=H^3*e-q
 let x2:=2*H*(R*e)
 let x3:=H^3*e+q
 let x4:= -2*H*m*(24*G)*K0
 have HN:R*u0^2+u1^2=K0^3+113246208*R^3*G^6*d*m^3:=norm_exact R B G d m
 have HV:=vh_cube H R T U G m d B f e u0 u1 rfl rfl rfl HN
 have ht:(![p,R*x1,-p+R*x2,R*x3,R*x4]:Fin 5→K)=![H*(R^2*e+(R*U*u0-T*u1)),R*(H^3*e-(T*u0+U*u1)),H*(R^2*e-(R*U*u0-T*u1)),R*(H^3*e+(T*u0+U*u1)),-2*R*H*m*(24*G)*K0]:=by
  funext i
  fin_cases i <;> simp [p,q,x1,x2,x3,x4] <;> ring
 have hs:sumCube (![p,R*x1,-p+R*x2,R*x3,R*x4])=0:=by rw [ht];exact HV
 exact secant_raw H R a2 p x1 x2 x3 x4 hs
#print axioms rawFirst_cube
#print axioms norm_exact
#print axioms vh_cube
#print axioms secant_raw
end AtlasD6GammaRawFirst
