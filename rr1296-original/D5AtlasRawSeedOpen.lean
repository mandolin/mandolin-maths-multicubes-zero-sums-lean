import D5AtlasRawInitialActual
namespace D5AtlasRawSeedOpen
open D5AtlasRawAxes D5AtlasRawInitialActual
variable {K:Type*}[Field K][CharZero K]
/-- The actual three-integer-parameter seed is the full indicated
    PROJECTIVE open chart over a field providing the square root c.
    This is an explicit inverse, not just a generic dimension count. -/
theorem seed_open_inverse (W:Fin 5→K)(c:K)(hC:cube W=0)
    (hV:V W≠0)(hc:c≠0)(hU:U W= -c^2*V W)
    (hr:(Y W+c*X W)/V W≠0):
    let r:=(Y W+c*X W)/V W
    let w:=Z W/V W
    Sraw c r w=fun i=>(12*c*r/V W)*W i:=by
  let v:=V W
  have hv:v≠0:=hV
  change U W= -c^2*v at hU
  let x:=X W/v
  let y:=Y W/v
  let z:=Z W/v
  let r:=y+c*x
  have hR:r=(Y W+c*X W)/V W:=by unfold r x y v;field_simp [hV]
  have hRn:r≠0:=by rw [hR];exact hr
  have hx:x*v=X W:=div_mul_cancel₀ _ hV
  have hy:y*v=Y W:=div_mul_cancel₀ _ hV
  have hz:z*v=Z W:=div_mul_cancel₀ _ hV
  have hcube: (U W)^3+v^3+3*U W*(X W)^2+3*v*(Y W)^2+4*(Z W)^3=0:=by
    unfold cube at hC
    unfold v U V X Y Z
    linear_combination 4*hC
  have hK:v^3*(c^6-1-4*z^3-3*(y^2-c^2*x^2))=0:=by
    rw [hU,←hx,←hy,←hz] at hcube
    linear_combination -hcube
  have HK:c^6-1-4*z^3=3*(y^2-c^2*x^2):=by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hK).resolve_left (pow_ne_zero _ hV))
  have HD:3*r^2-(c^6-1-4*z^3)=6*c*r*x:=by rw [HK];unfold r;ring
  have HDp:c*(3*r^2+(c^6-1-4*z^3))=6*c*r*y:=by rw [HK];unfold r;ring
  let S:=Sraw c r z
  have hUs:U S= -12*c*r*c^2:=by simp [S,U,Sraw];ring
  have hVs:V S=12*c*r:=by simp [S,V,Sraw];ring
  have hXs:X S=12*c*r*x:=by
    simp [S,X,Sraw]
    linear_combination 2*HD
  have hYs:Y S=12*c*r*y:=by
    simp [S,Y,Sraw]
    linear_combination 2*HDp
  have hZs:Z S=12*c*r*z:=by change 2*(6*c*r)*z=12*c*r*z;ring
  change Sraw c ((Y W+c*X W)/V W) (Z W/V W)=_
  rw [←hR]
  change S=fun i=>(12*c*r/v)*W i
  have EU:U S=(12*c*r/v)*U W:=by
    rw [hUs,hU]
    field_simp [hv] <;> ring
  have EV:V S=(12*c*r/v)*V W:=by rw [hVs];exact (div_mul_cancel₀ _ hV).symm
  have EX:X S=(12*c*r/v)*X W:=by rw [hXs,←hx];field_simp [hv]
  have EY:Y S=(12*c*r/v)*Y W:=by rw [hYs,←hy];field_simp [hv]
  have EZ:Z S=(12*c*r/v)*Z W:=by rw [hZs,←hz];field_simp [hv]
  funext i
  fin_cases i
  · change S 0=(12*c*r/v)*W 0
    unfold U at EU;unfold X at EX
    linear_combination (EU+EX)/2
  · change S 1=(12*c*r/v)*W 1
    unfold V at EV;unfold Y at EY
    linear_combination (EV+EY)/2
  · change S 2=(12*c*r/v)*W 2
    unfold U at EU;unfold X at EX
    linear_combination (EU-EX)/2
  · change S 3=(12*c*r/v)*W 3
    unfold V at EV;unfold Y at EY
    linear_combination (EV-EY)/2
  · exact EZ
#print axioms seed_open_inverse
end D5AtlasRawSeedOpen
