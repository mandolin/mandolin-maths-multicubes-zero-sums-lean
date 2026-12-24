import D5NegativeValuation
namespace D5NormScaleSwap
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact D5OuterLocalBridge
variable {K:Type*}[Field K]

/-- Transfer the ray-normalized actual cubic root from d0 to d=V³d0. -/
noncomputable def normalizedCubicMap (d0 d V:K)(hV:V≠0)(hd:d=V^3*d0):B d0→+*B d:=
  AdjoinRoot.lift (AdjoinRoot.of (cubicP d)) (AdjoinRoot.of (cubicP d) V⁻¹*AdjoinRoot.root (cubicP d)) (by
    have H:=AdjoinRoot.eval₂_root (cubicP d)
    change ((X:Polynomial K)^3-C d).eval₂ (AdjoinRoot.of (cubicP d)) (AdjoinRoot.root (cubicP d))=0 at H
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at H
    have Hθ:AdjoinRoot.root (cubicP d)^3=AdjoinRoot.of (cubicP d) d:=sub_eq_zero.mp H
    change ((X:Polynomial K)^3-C d0).eval₂ (AdjoinRoot.of (cubicP d)) _=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,mul_pow,Hθ,←map_pow,←map_mul,hd]
    have E:V⁻¹^3*(V^3*d0)=d0:=by field_simp
    rw [E,sub_self])

theorem norm_scale (d0 d r U V c z Z:K)(hV:V≠0)(hr:U=V*r)(hd:d=V^3*d0)(hz:Z=V*z)
    (w:Six d0 r)(hw:w*star w=beta d0 r c z):
    ∃ W:Six d (U*V),W*star W=beta d (U*V) (c*V) Z:=by
  let F:=normalizedCubicMap d0 d V hV hd
  let e:=AdjoinRoot.of (cubicP d)
  let θ:=AdjoinRoot.root (cubicP d)
  have hF(x:K):F (AdjoinRoot.of (cubicP d0) x)=e x:=by
    unfold F normalizedCubicMap
    exact AdjoinRoot.lift_of _
  have hθ:F (AdjoinRoot.root (cubicP d0))=e V⁻¹*θ:=by
    unfold F normalizedCubicMap
    exact AdjoinRoot.lift_root _
  have H:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H
  rw [←pow_two,mul_assoc,←pow_two] at H
  have H':(F w.re)^2+e r*(F w.im)^2=e c*(e z-e V⁻¹*θ):=by
    have E:=congrArg F H
    rw [map_add,map_mul,map_mul,map_sub,map_pow,map_pow,hF,hF,hF,hθ] at E
    exact E
  let W:Six d (U*V):=⟨e V*F w.re,F w.im⟩
  refine ⟨W,?_⟩
  have hVV:e V*e V⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ hV,map_one]
  ext
  · simp only [W,beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg,hr,hz,map_mul]
    linear_combination (e V)^2*H'-(e c*e V*θ)*hVV
  · simp [W,beta,re_star,im_star] <;> ring

#print axioms normalizedCubicMap
#print axioms norm_scale
end D5NormScaleSwap

