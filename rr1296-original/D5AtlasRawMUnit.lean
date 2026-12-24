import D5PhasePolynomial
namespace D5AtlasRawMUnit
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5NormDivisibility D5ActualGuard D5QuadraticCubicNorm
variable {K:Type*}[Field K]
theorem guard_norm (d A:K)(x:Fin 6→K):
    guard d A (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)=QuadraticAlgebra.norm (triNorm d A (inputTri A x)):=by
  let Q0:=inputTri A x
  let D:Q A:=QuadraticAlgebra.C d
  apply QuadraticAlgebra.algebraMap_injective (a:=-A) (b:=0)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have H:star (triNorm d A Q0)=N D (star (Q0 0)) (star (Q0 1)) (star (Q0 2)):=by
    unfold triNorm
    exact D5ActualEtaNorm.star_N (-A) d (Q0 0) (Q0 1) (Q0 2)
  change _=N D (Q0 0) (Q0 1) (Q0 2)*star (triNorm d A Q0)
  rw [H,N_mul]
  have E0:Q0 0*star (Q0 0)+D*(Q0 1*star (Q0 2)+Q0 2*star (Q0 1))=
    algebraMap K (Q A) ((x 0)^2+2*d*x 1*x 2+A*((x 3)^2+2*d*x 4*x 5)):=by
    ext <;> simp [Q0,D,inputTri,re_star,im_star,re_mul,im_mul,pow_two] <;> ring
  have E1:Q0 0*star (Q0 1)+Q0 1*star (Q0 0)+D*Q0 2*star (Q0 2)=
    algebraMap K (Q A) (2*x 0*x 1+d*(x 2)^2+A*(2*x 3*x 4+d*(x 5)^2)):=by
    ext <;> simp [Q0,D,inputTri,re_star,im_star,re_mul,im_mul,pow_two] <;> ring
  have E2:Q0 0*star (Q0 2)+Q0 1*star (Q0 1)+Q0 2*star (Q0 0)=
    algebraMap K (Q A) ((x 1)^2+2*x 0*x 2+A*((x 4)^2+2*x 3*x 5)):=by
    ext <;> simp [Q0,D,inputTri,re_star,im_star,re_mul,im_mul,pow_two] <;> ring
  rw [E0,E1,E2]
  change _=N ((algebraMap K (Q A)) d) _ _ _
  rw [N_map]
  rfl
/-- m≠0 itself makes the original physical δ a unit, so a
    good point for m and e automatically avoids rank≤4. -/
theorem m_unit (d A:K)(eta:Q A)(x:Fin 6→K)
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0):IsUnit (mkSix d A x):=by
  apply mkSix_unit
  rw [guard_norm]
  intro E
  apply hm
  unfold lambdaPoly
  rw [QuadraticAlgebra.norm_star,map_mul,E,mul_zero]
#print axioms guard_norm
#print axioms m_unit
end D5AtlasRawMUnit

