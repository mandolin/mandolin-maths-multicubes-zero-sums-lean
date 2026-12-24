import D5RamifiedBetaSeed
namespace D5SplitBetaNoGuard
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
variable {K:Type*}[Field K]

/-- A true split quadratic scalar makes every actual cubic beta a norm,
    with no assumptions on d or beta and no finite-field rank guard. -/
theorem split_beta_seed (d A C0 Z j:K)(h2:(2:K)≠0)(hj:j^2= -A)(hjn:j≠0):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  let e:=AdjoinRoot.of (cubicP d)
  let B:=e C0*(e Z-AdjoinRoot.root (cubicP d))
  let f:=e ((2:K)⁻¹)*(B+1)
  let g:=e ((2*j)⁻¹)*(B-1)
  have H:e A*e ((2*j)⁻¹)^2= -(e ((2:K)⁻¹))^2:=by
    rw [←map_pow,←map_mul,←map_pow,←map_neg]
    congr 1
    field_simp
    linear_combination hj
  have H2:4*(e ((2:K)⁻¹))^2=1:=by
    rw [←map_pow,←map_ofNat e 4,←map_mul]
    norm_num
    rw [←map_mul,mul_inv_cancel₀ (by rw [show (4:K)=2^2 by ring]; exact pow_ne_zero _ h2),map_one]
  refine ⟨⟨f,g⟩,?_⟩
  ext
  · simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg]
    change f*f+e A*g*g=B
    dsimp [f,g]
    linear_combination (B-1)^2*H+B*H2
  · simp [f,g,beta,re_star,im_star] <;> ring

#print axioms split_beta_seed
end D5SplitBetaNoGuard

