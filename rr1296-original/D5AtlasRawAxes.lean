import D5RayFirstGCDActual
import D5RaySecondGlobalWitness
namespace D5AtlasRawAxes
open D5RayMove D5RayFirstGCDBox
variable {R:Type*}[CommRing R]

def Sraw (c r w:R):Fin 5→R:=
 let t:=6*c*r
 let D:=3*r^2
 let K0:=c^6-1-4*w^3
 ![-t*c^2+D-K0,t+c*(D+K0),-t*c^2-D+K0,t-c*(D+K0),2*t*w]
def Araw (c r w:R):Fin 5→R:=![Sraw c r w 1,Sraw c r w 2,Sraw c r w 0,Sraw c r w 3,Sraw c r w 4]
def swap12 (P:Fin 5→R):Fin 5→R:=![P 1,P 0,P 2,P 3,P 4]
def swap13 (P:Fin 5→R):Fin 5→R:=![P 2,P 1,P 0,P 3,P 4]
def rawFirst (P:Fin 5→R)(a b:R):Fin 5→R:=Yscaled (P 0+P 1) (P 2+P 3) (P 0) (P 1) (P 2) (P 3) (P 4) a b
def rawD (P:Fin 5→R)(a b:R):R:=(P 0+P 1)*a^2+(P 2+P 3)*b^2
def rawJ (P:Fin 5→R)(a b:R):R:=(P 0+P 1)*(P 0-P 1)*a+(P 2+P 3)*(P 2-P 3)*b
def U (P:Fin 5→R):R:=P 0+P 2
def V (P:Fin 5→R):R:=P 1+P 3
def X (P:Fin 5→R):R:=P 0-P 2
def Y (P:Fin 5→R):R:=P 1-P 3
def Z (P:Fin 5→R):R:=P 4

theorem first_axis (P:Fin 5→R):rawFirst P 1 0=fun i=>(P 0+P 1)*swap12 P i:=by
  funext i
  fin_cases i <;> simp [rawFirst,Yscaled,swap12] <;> ring

theorem second_axis (Q:Fin 5→R):secondW Q 1 0=swap13 Q:=by
  funext i
  fin_cases i <;> simp [secondW,swap13] <;> ring

theorem first_D_zero (P:Fin 5→R)(a b:R)(hD:rawD P a b=0):
    rawFirst P a b=fun i=>-(rawJ P a b)*(![a,-a,b,-b,0]:Fin 5→R) i:=by
  funext i
  unfold rawD at hD
  fin_cases i <;> simp [rawFirst,Yscaled,hD,rawJ] <;> ring

theorem raw_first_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b:R):
    (fun i=>f (rawFirst P a b i))=rawFirst (fun i=>f (P i)) (f a) (f b):=by
  have E:=D5RayFirstGCDActual.map_scaled f (P 0+P 1) (P 2+P 3) (P 0) (P 1) (P 2) (P 3) (P 4) a b
  simpa only [rawFirst,map_add] using E

theorem first_axis_congruence {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b:R)
    (ha:f a=1)(hb:f b=0):
    (fun i=>f (rawFirst P a b i))=fun i=>(f (P 0)+f (P 1))*swap12 (fun i=>f (P i)) i:=by
  rw [raw_first_map,ha,hb,first_axis]

theorem second_axis_congruence {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R)
    (ha:f a=1)(hk:f k=0):
    (fun i=>f (secondW Q a k i))=swap13 (fun i=>f (Q i)):=by
  rw [D5RaySecondGlobalWitness.second_map,ha,hk,second_axis]

theorem seed_UV_scaled (c r w rho:R):
    let W:Fin 5→R:=fun i=>rho*Sraw c r w i
    U W= -c^2*V W∧V W=rho*12*c*r∧Y W+c*X W=rho*12*c*r^2:=by
  simp [U,V,X,Y,Sraw]
  exact ⟨by ring,by ring,by ring⟩

/-- Actual d0 full prime-power axis: if same raw P0 is -q0*A
    modulo the selected p^e, first/second axis choices give one
    common rho times the actual original S, no normalization. -/
theorem d0_axis_raw (P0:Fin 5→R)(q0 c r w:R)
    (hP:∀ i,P0 i= -q0*Araw c r w i):
    secondW (rawFirst P0 1 0) 1 0=fun i=>(-q0*(P0 0+P0 1))*Sraw c r w i:=by
  rw [first_axis,second_axis]
  funext i
  fin_cases i <;> simp [swap12,swap13,hP,Araw] <;> ring

theorem d0_axis_guards (P0:Fin 5→R)(q0 c r w:R)
    (hP:∀ i,P0 i= -q0*Araw c r w i)
    (hq:IsUnit q0)(hu:IsUnit (P0 0+P0 1))(hc:IsUnit c)(hr:IsUnit r)(h12:IsUnit (12:R)):
    let W:=secondW (rawFirst P0 1 0) 1 0
    IsUnit (U W)∧IsUnit (V W)∧-(U W*V W)=(c*V W)^2∧IsUnit (V W*(Y W+c*X W)):=by
  let rho:= -q0*(P0 0+P0 1)
  have hρ:IsUnit rho:=hq.neg.mul hu
  rw [show secondW (rawFirst P0 1 0) 1 0=(fun i=>rho*Sraw c r w i) from d0_axis_raw P0 q0 c r w hP]
  obtain ⟨hU,hV,hY⟩:=seed_UV_scaled c r w rho
  have hV':IsUnit (V (fun i=>rho*Sraw c r w i)):=by rw [hV];exact ((hρ.mul h12).mul hc).mul hr
  refine ⟨?_,hV',?_,?_⟩
  · rw [hU];exact (hc.pow 2).neg.mul hV'
  · rw [hU];ring
  · rw [hY];exact hV'.mul (((hρ.mul h12).mul hc).mul (hr.pow 2))

/-- Actual D1 full prime-power axis. Third reverse step sees the
    fixed same raw center (not a primitive vector). -/
theorem D1_axis_raw (P0:Fin 5→R)(a b:R)(hD:rawD P0 a b=0):
    secondW (rawFirst P0 a b) 1 0=fun i=>-(rawJ P0 a b)*(![b,-a,a,-b,0]:Fin 5→R) i:=by
  rw [first_D_zero P0 a b hD,second_axis]
  funext i
  fin_cases i <;> simp [swap13]

theorem D1_axis_guards (P0:Fin 5→R)(a b:R)(hD:rawD P0 a b=0)
    (hJ:IsUnit (rawJ P0 a b))(hab:IsUnit (a+b))(hdiff:IsUnit (b-a))(h2:IsUnit (2:R)):
    let W:=secondW (rawFirst P0 a b) 1 0
    IsUnit (U W)∧IsUnit (V W)∧-(U W*V W)=(V W)^2∧X W=Y W∧IsUnit (V W*(Y W+X W)):=by
  rw [D1_axis_raw P0 a b hD]
  let W:Fin 5→R:=fun i=>-(rawJ P0 a b)*(![b,-a,a,-b,0]:Fin 5→R) i
  let rho:= -(rawJ P0 a b)
  have hρ:IsUnit rho:=hJ.neg
  have HU:U W=rho*(a+b):=by simp [U,W,rho];ring
  have HV:V W= -U W:=by simp [U,V,W] <;> ring
  have HXY:X W=Y W:=by simp [X,Y,W] <;> ring
  have HS:Y W+X W=rho*2*(b-a):=by simp [X,Y,W,rho];ring
  have Hunit:IsUnit (U W):=by rw [HU];exact hρ.mul hab
  have HVunit:IsUnit (V W):=by rw [HV];exact Hunit.neg
  refine ⟨Hunit,HVunit,?_,HXY,?_⟩
  · rw [HV];ring
  · rw [HS];exact HVunit.mul ((hρ.mul h2).mul hdiff)
#print axioms first_axis_congruence
#print axioms second_axis_congruence
#print axioms d0_axis_raw
#print axioms d0_axis_guards
#print axioms D1_axis_raw
#print axioms D1_axis_guards
end D5AtlasRawAxes
