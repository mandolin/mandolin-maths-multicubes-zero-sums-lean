import D6GammaRawFirst
namespace AtlasD6GammaFinal
open AtlasD6GammaRawFirst Finset
variable {K:Type*}[CommRing K]
def secant (a x:Fin 5→K):Fin 5→K:=fun i=>polar a x*x i-polar x a*a i
theorem secant_cube (a x:Fin 5→K)(ha:sumCube a=0)(hx:sumCube x=0):sumCube (secant a x)=0:=by
 unfold secant
 simp only [sub_eq_add_neg,←neg_mul]
 rw [three_mix,hx,ha]
 ring
def anchor1 (H a:K):Fin 5→K:=![H,-H,a,-a,0]
def anchor2 (t:K):Fin 5→K:=
 ![-1+17*t-75*t^2+96*t^3-93*t^4+36*t^5-4*t^6,
 9-29*t+53*t^2-106*t^3+110*t^4-48*t^5+8*t^6,
 -6+31*t-47*t^2+44*t^3+21*t^4-20*t^5+4*t^6,
 -8+19*t-18*t^2+47*t^3-52*t^4+12*t^5,
 10*t-27*t^2+45*t^3-82*t^4+44*t^5-8*t^6]
lemma anchor1_cube (H a:K):sumCube (anchor1 H a)=0:=by simp [sumCube,anchor1,Fin.sum_univ_succ];ring
lemma anchor2_cube (t:K):sumCube (anchor2 t)=0:=by simp [sumCube,anchor2,Fin.sum_univ_succ];ring
def final (t H a:K)(x:Fin 5→K):Fin 5→K:=secant (anchor2 t) (secant (anchor1 H a) x)
theorem final_cube (t H a:K)(x:Fin 5→K)(hx:sumCube x=0):sumCube (final t H a x)=0:=
 secant_cube _ _ (anchor2_cube t) (secant_cube _ _ (anchor1_cube H a) hx)
theorem scaled_final_cube (t H a tail:K)(x:Fin 5→K)(hx:sumCube x=0):
 sumCube (fun i=>tail*final t H a x i)=0:=by
 unfold sumCube
 simp only [mul_pow,←Finset.mul_sum]
 change tail^3*sumCube (final t H a x)=0
 rw [final_cube _ _ _ _ hx,mul_zero]
#print axioms final_cube
#print axioms scaled_final_cube
end AtlasD6GammaFinal
