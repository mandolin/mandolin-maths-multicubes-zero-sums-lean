import D5SixNormBridge
namespace D5SixNormLaws
open QuadraticAlgebra Polynomial D5NormCoeffExact D5NormDivisibility
open D5SixNormBridge D5CubicNormMap D5ActualEtaNorm D5GeneralCubicRepr
variable {K:Type*}[Field K]

/-- Scalar quadratic element in the actual six-dimensional algebra. -/
noncomputable def scalar (d A:K):Q A→+*Six d A where
  toFun q:=⟨AdjoinRoot.of (cubicP d) q.re,AdjoinRoot.of (cubicP d) q.im⟩
  map_one':=by ext <;> simp
  map_zero':=by ext <;> simp
  map_add' x y:=by ext <;> simp only [re_add,im_add,map_add]
  map_mul' x y:=by
    ext <;> simp only [re_mul,im_mul,map_add,map_mul,map_neg,map_zero]

theorem scalar_star (d A:K)(q:Q A):scalar d A (star q)=star (scalar d A q):=by
  change (⟨AdjoinRoot.of (cubicP d) (star q).re,AdjoinRoot.of (cubicP d) (star q).im⟩:Six d A)=
    star ⟨AdjoinRoot.of (cubicP d) q.re,AdjoinRoot.of (cubicP d) q.im⟩
  ext <;> simp only [re_star,im_star,map_neg,map_add,map_mul,map_zero,zero_mul,mul_zero,add_zero]

theorem phi_scalar (d A:K)(q:Q A):
    phi d A (scalar d A q)=AdjoinRoot.of _ q:=by
  change base d A (AdjoinRoot.of (cubicP d) q.re)+j d A*base d A (AdjoinRoot.of (cubicP d) q.im)=_
  rw [base_of,base_of,j,←map_mul,←map_add]
  congr 1
  exact (pair_Q A q.re q.im).symm

theorem sixNorm_scalar (d A:K)(q:Q A):sixNorm d A (scalar d A q)=q^3:=by
  change normMap _ (phi d A (scalar d A q))=_
  rw [phi_scalar,normMap_of]

theorem sixNorm_star (d A:K)(u:Six d A):sixNorm d A (star u)=star (sixNorm d A u):=by
  obtain ⟨r,a,e,hr⟩:=cubic_repr d u.re
  obtain ⟨g,b,s,hs⟩:=cubic_repr d u.im
  have H:u=⟨AdjoinRoot.mk (cubicP d) (quad r a e),AdjoinRoot.mk (cubicP d) (quad g b s)⟩:=by ext <;> assumption
  rw [H,sixNorm_quad,QuadraticAlgebra.star_mk]
  have Hn: -(AdjoinRoot.mk (cubicP d) (quad g b s))=AdjoinRoot.mk (cubicP d) (quad (-g) (-b) (-s)):=by
    rw [←map_neg]
    congr 1
    simp only [quad,map_neg]
    ring
  rw [Hn]
  simp only [zero_mul,add_zero,sixNorm_quad,star_N,QuadraticAlgebra.star_mk]


#print axioms scalar_star
#print axioms phi_scalar
#print axioms sixNorm_scalar
#print axioms sixNorm_star
end D5SixNormLaws
