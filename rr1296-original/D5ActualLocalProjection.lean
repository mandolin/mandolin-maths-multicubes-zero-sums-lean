import D5ActualAllPlaces
namespace D5ActualLocalProjection
open Polynomial QuadraticAlgebra D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
variable {K L:Type*}[Field K][Field L]

/-- Every completion-factor containing the same cubic root inherits
    the exact actual six-dimensional norm; no re-selection. -/
theorem eval_local_norm (i:K→+*L)(d A C0 Z:K)(θ:L)(hθ:θ^3=i d)
    (w:Six d A)(hw:w*star w=beta d A C0 Z):
    ∃ a b:L,a^2+i A*b^2=i C0*(i Z-θ):=by
  let f:AdjoinRoot (cubicP d)→+*L:=AdjoinRoot.lift i θ (by
    change ((X:Polynomial K)^3-C d).eval₂ i θ=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,hθ,sub_self])
  have H:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H
  rw [←pow_two,mul_assoc,←pow_two] at H
  have E:=congrArg f H
  change f (w.re^2+AdjoinRoot.of (cubicP d) A*w.im^2)=f (AdjoinRoot.of (cubicP d) C0*(AdjoinRoot.of (cubicP d) Z-AdjoinRoot.root (cubicP d))) at E
  simp only [map_add,map_mul,map_pow,map_sub] at E
  have hof (x:K):f (AdjoinRoot.of (cubicP d) x)=i x:=AdjoinRoot.lift_of _
  have hroot:f (AdjoinRoot.root (cubicP d))=θ:=AdjoinRoot.lift_root _
  rw [hof,hof,hof,hroot] at E
  exact ⟨f w.re,f w.im,E⟩

/-- Factor-local equation at a rational completion where the original
    data map by exactly the specified embeddings. -/
theorem same_factor_local (i:K→+*L)(d A C0 Z:K)
    (θ:L)(hθ:θ^3=i d)
    (hW:∃ w:Six d A,w*star w=beta d A C0 Z):
    ∃ a b:L,a^2+i A*b^2=i C0*(i Z-θ):=by
  obtain ⟨w,hw⟩:=hW
  exact eval_local_norm i d A C0 Z θ hθ w hw
#print axioms eval_local_norm
#print axioms same_factor_local
end D5ActualLocalProjection
