import D5AtlasRawInitialActual
import D5AtlasRawFirstD0
namespace D5AtlasRawEarlyReady
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawFirstD0 D5RayMove
variable {R:Type*}[CommRing R]
variable {K:Type*}[Field K]
/-- On the exact one raw original target and actual seed, initial
    d0-axis condition yields the second early box's physical
    B,A and XYZ guards. -/
theorem seed_early (f:R→+*K)(P:Fin 5→R)(c r w a b:R)
    (hD:f (polar (Araw c r w) P)=0)
    (hq:f (polar P (Araw c r w))≠0)(hc:f c≠0)(hr:f r≠0)
    (hA:Araw (f c) (f r) (f w) 0+Araw (f c) (f r) (f w) 1≠0)
    (h12:(12:K)≠0)(ha:f a=1)(hb:f b=0):
    let P0:=secant (Araw c r w) P
    let Q:=fun i=>f (rawFirst P0 a b i)
    Q 0+Q 2≠0∧Q 1+Q 3≠0∧
      (X (swap13 Q)≠0∨Y (swap13 Q)≠0∨Z (swap13 Q)≠0):=by
  let P0:=secant (Araw c r w) P
  let Q:=fun i=>f (rawFirst P0 a b i)
  let q:Fin 5→K:=fun i=>f (P0 i)
  have E:Q=rawFirst q 1 0:=by
    unfold Q
    rw [raw_first_map,ha,hb]
  have hP0:∀ i,q i= -f (polar P (Araw c r w))*Araw (f c) (f r) (f w) i:=d0_axis_map f P c r w hD
  have hu:IsUnit (q 0+q 1):=by rw [hP0,hP0,←mul_add];exact (isUnit_iff_ne_zero.mpr hq).neg.mul (isUnit_iff_ne_zero.mpr hA)
  have H:=d0_axis_guards q (f (polar P (Araw c r w))) (f c) (f r) (f w) hP0
    (isUnit_iff_ne_zero.mpr hq) hu (isUnit_iff_ne_zero.mpr hc) (isUnit_iff_ne_zero.mpr hr) (isUnit_iff_ne_zero.mpr h12)
  rw [←E,second_axis] at H
  obtain ⟨hU,hV,_,hXYZ⟩:=H
  refine ⟨?_,?_,?_⟩
  · simpa [U,swap13,add_comm] using (isUnit_iff_ne_zero.mp hU)
  · simpa [V,swap13] using (isUnit_iff_ne_zero.mp hV)
  · by_contra! Hbad
    have HH:=isUnit_iff_ne_zero.mp hXYZ
    apply HH
    rw [Hbad.1,Hbad.2.1,mul_zero,zero_add,mul_zero]

theorem D1_early (P:Fin 5→K)(a b:K)(hD:rawD P a b=0)
    (hJ:rawJ P a b≠0)(hab:a+b≠0)(hdiff:b-a≠0)(h2:(2:K)≠0):
    let Q:=rawFirst P a b
    Q 0+Q 2≠0∧Q 1+Q 3≠0∧
      (X (swap13 Q)≠0∨Y (swap13 Q)≠0∨Z (swap13 Q)≠0):=by
  have H:=D1_axis_guards P a b hD (isUnit_iff_ne_zero.mpr hJ) (isUnit_iff_ne_zero.mpr hab) (isUnit_iff_ne_zero.mpr hdiff) (isUnit_iff_ne_zero.mpr h2)
  rw [second_axis] at H
  obtain ⟨hU,hV,_,_,hXYZ⟩:=H
  refine ⟨?_,?_,?_⟩
  · simpa [U,swap13,add_comm] using (isUnit_iff_ne_zero.mp hU)
  · simpa [V,swap13] using (isUnit_iff_ne_zero.mp hV)
  · by_contra! Hbad
    have HH:=isUnit_iff_ne_zero.mp hXYZ
    apply HH
    rw [Hbad.1,Hbad.2.1,zero_add,mul_zero]
#print axioms seed_early
#print axioms D1_early
end D5AtlasRawEarlyReady

