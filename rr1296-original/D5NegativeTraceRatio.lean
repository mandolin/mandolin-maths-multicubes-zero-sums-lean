import D5Padic2K2Integral
namespace D5NegativeTraceRatio
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5OuterLocalBridge
variable {K:Type*}[Field K]

theorem scalar_norm (d A:K)(v:Q A):
    QuadraticAlgebra.norm (scalar d A v)=AdjoinRoot.of (cubicP d) (QuadraticAlgebra.norm v):=by
  simp only [QuadraticAlgebra.norm_def,scalar,MonoidHom.coe_mk,OneHom.coe_mk,RingHom.coe_mk,zero_mul,add_zero,neg_mul,sub_neg_eq_add,map_add,map_mul]

/-- Negative-z ratio expressed as an actual quotient of two true
    near-one norms; valid even at p2 where near-one squares need not
    exist. Uses same original scalar total conic. -/
theorem negative_trace_ratio (d A C0 Z h k t:K)(hzt:Z*t=1)
    (hH:h^2+A*k^2=C0*(Z^3-d))
    (w1 w2:Six d A)
    (h1:QuadraticAlgebra.norm w1=1-AdjoinRoot.of (cubicP d) t*AdjoinRoot.root (cubicP d))
    (h2:QuadraticAlgebra.norm w2=AdjoinRoot.of (cubicP d) (1-d*t^3))
    (hu:IsUnit w2):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  let e:=AdjoinRoot.of (cubicP d)
  let θ:=AdjoinRoot.root (cubicP d)
  let H:Q A:=⟨h,k⟩
  let S:Q A:=QuadraticAlgebra.C t
  let q:=((hu.unit⁻¹:(Six d A)ˣ):Six d A)
  let W:=scalar d A S*w1*q*scalar d A H
  have hq:q*w2=1:=by
    calc
      _=q*(hu.unit:Six d A):=congrArg (fun z=>q*z) hu.unit_spec.symm
      _=1:=Units.inv_mul _
  have hW:W*w2=scalar d A S*w1*scalar d A H:=by
    dsimp [W]
    calc
      _=(scalar d A S*w1*scalar d A H)*(q*w2):=by ring
      _=_:=by rw [hq,mul_one]
  have hN:QuadraticAlgebra.norm W * QuadraticAlgebra.norm w2 =
      e (QuadraticAlgebra.norm S)*(1-e t*θ)*e (QuadraticAlgebra.norm H):=by
    calc
      _=QuadraticAlgebra.norm (W*w2):=(map_mul _ _ _).symm
      _=QuadraticAlgebra.norm (scalar d A S*w1*scalar d A H):=congrArg QuadraticAlgebra.norm hW
      _=_:=by simp only [map_mul,scalar_norm,h1];rfl
  have H0:QuadraticAlgebra.norm H=C0*(Z^3-d):=by
    rw [QuadraticAlgebra.norm_def]
    simpa [H,pow_two,mul_assoc] using hH
  have HS:QuadraticAlgebra.norm S=t^2:=by simp [S,QuadraticAlgebra.norm_def,pow_two]
  rw [H0,HS] at hN
  have hzt':e Z*e t=1:=by rw [←map_mul,hzt,map_one]
  have HH:QuadraticAlgebra.norm W=e C0*(e Z-θ):=by
    apply (hu.map QuadraticAlgebra.norm).mul_right_cancel
    rw [hN,h2]
    simp only [map_mul,map_sub,map_pow,map_one]
    have H1:(e t)^2*((e Z)^3-e d)=e Z*(1-e d*(e t)^3):=by
      have E:(e Z*e t)^2=1:=by rw [hzt',one_pow]
      linear_combination e Z*E+e d*(e t)^2*hzt'
    linear_combination e C0*(1-e t*θ)*H1-θ*e C0*(1-e d*(e t)^3)*hzt'
  refine ⟨W,?_⟩
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,HH]
  rfl
#print axioms scalar_norm
#print axioms negative_trace_ratio
end D5NegativeTraceRatio

