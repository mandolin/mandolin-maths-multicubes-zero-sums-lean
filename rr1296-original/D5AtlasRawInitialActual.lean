import D5AtlasRawAxes
namespace D5AtlasRawInitialActual
open D5AtlasRawAxes
variable {R:Type*}[CommRing R]
def cube (P:Fin 5→R):R:=P 0^3+P 1^3+P 2^3+P 3^3+P 4^3
def polar (A P:Fin 5→R):R:=A 0^2*P 0+A 1^2*P 1+A 2^2*P 2+A 3^2*P 3+A 4^2*P 4
def secant (A P:Fin 5→R):Fin 5→R:=fun i=>polar A P*P i-polar P A*A i
theorem seed_cubic (c r w:R):cube (Araw c r w)=0:=by
  simp [cube,Araw,Sraw]
  ring
theorem secant_cubic (A P:Fin 5→R)(hA:cube A=0)(hP:cube P=0):
    cube (secant A P)=0:=by
  let d:=polar A P
  let q:=polar P A
  have H (d q:R):cube (fun i=>d*P i-q*A i)=d^3*cube P-3*d^2*q*polar P A+3*d*q^2*polar A P-q^3*cube A:=by
    unfold cube polar
    ring
  change cube (fun i=>d*P i-q*A i)=0
  rw [H,hP,hA]
  change d^3*0-3*d^2*q*q+3*d*q^2*d-q^3*0=0
  ring
theorem seed_secant_cubic (P:Fin 5→R)(c r w:R)(hP:cube P=0):cube (secant (Araw c r w) P)=0:=secant_cubic _ _ (seed_cubic c r w) hP
theorem polar_map {S:Type*}[CommRing S](f:R→+*S)(A P:Fin 5→R):
    f (polar A P)=polar (fun i=>f (A i)) (fun i=>f (P i)):=by simp [polar,map_add,map_mul,map_pow]
theorem A_map {S:Type*}[CommRing S](f:R→+*S)(c r w:R):
    (fun i=>f (Araw c r w i))=Araw (f c) (f r) (f w):=by
  funext i;fin_cases i <;> simp [Araw,Sraw,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat]
theorem d0_axis_map {S:Type*}[CommRing S](f:R→+*S)(P:Fin 5→R)(c r w:R)
    (hD:f (polar (Araw c r w) P)=0):
    ∀ i,f (secant (Araw c r w) P i)=
      -f (polar P (Araw c r w))*Araw (f c) (f r) (f w) i:=by
  intro i
  simp only [secant,map_sub,map_mul,hD,zero_mul,zero_sub]
  rw [congrFun (A_map f c r w) i]
  ring
#print axioms seed_secant_cubic
#print axioms d0_axis_map
end D5AtlasRawInitialActual

