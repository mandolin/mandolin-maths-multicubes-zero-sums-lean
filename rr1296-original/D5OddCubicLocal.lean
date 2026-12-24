import D5ActualNormQuotient
namespace D5OddCubicLocal
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5NormDivisibility
open D5CubicNormMap D5ActualNormGroups D5ActualNormQuotient D5OuterLocalBridge
variable {K:Type*}[Field K]

/-- The actual cubic norm of the original beta is a quadratic norm of
    the original conic, not a new compatible choice. Once local
    reciprocity gives the cardinalities (nonsplit cubic field case),
    this produces the exact original six-dimensional beta seed. -/
theorem actual_odd_cubic_beta_seed (d A C0 Z h k:K)
    [Fintype (QBase A)][Fintype (QCub d A)]
    (h1:Fintype.card (QBase A)=2)(h2:Fintype.card (QCub d A)=2)
    (hc:C0≠0)(hz:Z^3-d≠0)(hH:h^2+A*k^2=C0*(Z^3-d)):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  let bv:B d:=AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0)
  have Hrepr:bv=AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d)):=by
    unfold bv quad
    simp only [map_add,map_mul,map_neg,map_zero,zero_mul,add_zero,AdjoinRoot.mk_C]
    rw [show AdjoinRoot.mk (cubicP d) X=AdjoinRoot.root (cubicP d) from rfl]
    ring
  have HN:N d (C0*Z) (-C0) 0=C0^3*(Z^3-d):=by unfold N;ring
  have hu:IsUnit bv:=D5CubicAdjActual.quad_unit _ _ _ _ (by rw [HN];exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hz))
  let u:=hu.unit
  let H0:Q A:=QuadraticAlgebra.C C0*⟨h,k⟩
  have hN0:QuadraticAlgebra.norm H0=C0^3*(Z^3-d):=by
    rw [QuadraticAlgebra.norm_def]
    simp only [H0,re_mul,im_mul,re_C,im_C,zero_mul,mul_zero,add_zero,sub_zero,mul_neg,neg_mul,sub_neg_eq_add]
    linear_combination C0^2*hH
  have hu0:IsUnit H0:=QuadraticAlgebra.isUnit_iff_norm_isUnit.2 (by rw [hN0];exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) hz))
  have hNorm:normU d u∈normGroup A:=by
    refine ⟨hu0.unit,?_⟩
    apply Units.ext
    change QuadraticAlgebra.norm (hu0.unit:Q A)=normMap d (u:B d)
    rw [hu0.unit_spec,hu.unit_spec,hN0]
    change _=normMap d (AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0))
    rw [normMap_quad,HN]
  have hn:=actual_cubic_norm_descent d A h1 h2 u hNorm
  obtain ⟨w,hw⟩:=hn
  have HH:=congrArg (fun x:(B d)ˣ=>(x:B d)) hw
  change QuadraticAlgebra.norm (w:Six d A)=(u:B d) at HH
  rw [hu.unit_spec] at HH
  refine ⟨w,?_⟩
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,HH,Hrepr]
  rfl

#print axioms actual_odd_cubic_beta_seed
end D5OddCubicLocal

