import D5AtlasRawClearCoeffs
namespace D5AtlasRawScalePhase
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5NormDivisibility D5AtlasRawDeltaDet
variable {K:Type}[Field K]
theorem triMul_scale_left (d A:K)(q:Q A)(w x:Tri A):
    triMul d A (triScale A q w) x=triScale A q (triMul d A w x):=by
  funext i
  fin_cases i <;> simp [triMul,triScale] <;> ring
theorem triScale_comp (A:K)(q r:Q A)(x:Tri A):
    triScale A q (triScale A r x)=triScale A (q*r) x:=by
  funext i;simp [triScale,mul_assoc]
theorem scalar_mul_C (A c d:K):(QuadraticAlgebra.C c:Q A)*QuadraticAlgebra.C d=QuadraticAlgebra.C (c*d):=by
  ext <;> simp [re_mul,im_mul]
theorem star_scalar (A c:K):star (QuadraticAlgebra.C c:Q A)=QuadraticAlgebra.C c:=by
  ext <;> simp [re_star,im_star]
theorem triNorm_scale (d A:K)(q:Q A)(w:Tri A):
    triNorm d A (triScale A q w)=q^3*triNorm d A w:=by
  simp [triNorm,triScale,N]
  ring
theorem w_scale (d A a b:K)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    wPoly d A (triScale A (QuadraticAlgebra.C a) w) (QuadraticAlgebra.C b*eta) x=
      triScale A (QuadraticAlgebra.C (a*b)) (wPoly d A w eta x):=by
  unfold wPoly
  rw [triMul_scale_left,triMul_scale_left,triScale_comp,star_mul,star_scalar,triScale_comp]
  congr 1
  rw [←scalar_mul_C]
  ring
theorem lambda_scale (d A b:K)(eta:Q A)(x:Fin 6→K):
    lambdaPoly d A (QuadraticAlgebra.C b*eta) x=QuadraticAlgebra.C b*lambdaPoly d A eta x:=by
  unfold lambdaPoly
  rw [mul_assoc,star_mul,star_scalar]
  exact mul_comm _ _
theorem norm_scalar (A c:K):QuadraticAlgebra.norm (QuadraticAlgebra.C c:Q A)=c^2:=by
  rw [QuadraticAlgebra.norm_def]
  simp [pow_two]
theorem norm_scale (d A b:K)(eta:Q A)(x:Fin 6→K):
    QuadraticAlgebra.norm (lambdaPoly d A (QuadraticAlgebra.C b*eta) x)=
      b^2*QuadraticAlgebra.norm (lambdaPoly d A eta x):=by
  rw [lambda_scale,map_mul,norm_scalar]
theorem fixed_norm_scale (d A a:K)(w:Tri A):
    QuadraticAlgebra.norm (triNorm d A (triScale A (QuadraticAlgebra.C a) w))=
      a^6*QuadraticAlgebra.norm (triNorm d A w):=by
  rw [triNorm_scale,map_mul,map_pow,norm_scalar]
  ring
theorem cross_scale (A c:K)(w:Tri A):
    cross A (triScale A (QuadraticAlgebra.C c) w)=c^2*cross A w:=by
  simp [cross,triScale,re_mul,im_mul]
  ring
theorem e_scale (A c:K)(w:Tri A):(triScale A (QuadraticAlgebra.C c) w 2).re=c*(w 2).re:=by
  simp [triScale,re_mul]
/-- Exact cleared polynomial scales compared to the original
    normalized phase w=wRaw/R and lambda=lambdaRaw/R.
    These are integer scalar products at the original delta,
    not a change of the target or quotienting the output. -/
theorem normalize_scales (d A aw ae R:K)(hR:R≠0)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    let W:=triScale A (QuadraticAlgebra.C R⁻¹) (wPoly d A w eta x)
    let L:=QuadraticAlgebra.C R⁻¹*lambdaPoly d A eta x
    QuadraticAlgebra.norm (lambdaPoly d A (QuadraticAlgebra.C ae*eta) x)=
      (ae*R)^2*QuadraticAlgebra.norm L∧
    cross A (wPoly d A (triScale A (QuadraticAlgebra.C aw) w) (QuadraticAlgebra.C ae*eta) x)=
      (aw*ae*R)^2*cross A W∧
    (wPoly d A (triScale A (QuadraticAlgebra.C aw) w) (QuadraticAlgebra.C ae*eta) x 2).re=
      aw*ae*R*(W 2).re:=by
  dsimp only
  rw [norm_scale, map_mul,norm_scalar,w_scale,cross_scale,cross_scale,e_scale,e_scale]
  constructor
  · field_simp <;> ring
  constructor
  · field_simp <;> ring
  · field_simp <;> ring
#print axioms triMul_scale_left
#print axioms triNorm_scale
#print axioms w_scale
#print axioms lambda_scale
#print axioms norm_scale
#print axioms fixed_norm_scale
#print axioms cross_scale
#print axioms e_scale
#print axioms normalize_scales
end D5AtlasRawScalePhase


