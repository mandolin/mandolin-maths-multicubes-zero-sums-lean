import D5NegativeNormalized
namespace D5NormPairSwap
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
variable {K:Type*}[Field K]

/-- Original reciprocal pair normalization never changes solvability of
    the actual six-dimensional beta norm; the correction is explicit. -/
theorem pair_swap_seed (d U V c Z:K)(hU:U≠0)
    (w:Six d (V*U))(hw:w*star w=beta d (V*U) (c*U) Z):
    ∃ W:Six d (U*V),W*star W=beta d (U*V) (c*V) Z:=by
  have H:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H
  let e:=AdjoinRoot.of (cubicP d)
  let t:=AdjoinRoot.root (cubicP d)
  let W:Six d (U*V):=⟨-(e V*w.im),e U⁻¹*w.re⟩
  refine ⟨W,?_⟩
  have hUi:e U*e U⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ hU,map_one]
  ext
  · simp only [W,beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg,map_mul]
    have Ht:e V*e U⁻¹*(w.re*w.re+e V*e U*w.im*w.im)=e V*e U⁻¹*(e c*e U*(e Z-t)):=by
      have H0: w.re*w.re+e V*e U*w.im*w.im=e c*e U*(e Z-t):=by
        simpa only [e,t,map_mul] using H
      rw [H0]
    linear_combination Ht+(e V*e U⁻¹*w.re*w.re-(e V)^2*w.im^2+e V*e c*(e Z-t))*hUi
  · simp [W,beta,re_star,im_star] <;> ring
#print axioms pair_swap_seed
end D5NormPairSwap

