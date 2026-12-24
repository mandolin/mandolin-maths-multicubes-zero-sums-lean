import D5CompanionPadicSeed
namespace D5PadicUnitBetaSeed
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5OuterLocalBridge
open D5PadicGeneralNorm D5CubicFieldEmbedding D5ResidueCubic D5CubicAdjActual D5NormDivisibility
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- All actual cubic factors regular with unit beta and unit A:
    independent Hensel lift before Hasse, no Delta or p>18 guard. -/
theorem actual_unit_beta_seed (d A C0 Z:ZP)(hd:PadicInt.toZMod d≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(hA:PadicInt.toZMod A≠0)
    (hC0:PadicInt.toZMod C0≠0)(hB:(PadicInt.toZMod Z)^3-PadicInt.toZMod d≠0):
    ∃ w:Six (d:KP) (A:KP), w*star w=beta (d:KP) (A:KP) (C0:KP) (Z:KP):=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  let F:=cubicP d
  let B:=C C0*(C Z-X)
  have hF:F.map bar=cubicP (bar d):=by simp [F,cubicP]
  have Hsep:(F.map bar).Separable:=by rw [hF];exact cub_separable _ hd h3
  have Hbeta:IsUnit (AdjoinRoot.mk (F.map bar) (B.map bar)):=by
    rw [hF]
    simp only [B,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,map_mul,map_sub,AdjoinRoot.mk_C]
    apply IsUnit.mul
    · exact (isUnit_iff_ne_zero.mpr hC0).map (AdjoinRoot.of _)
    · have HN:N (bar d) (bar Z) (-1) 0=(bar Z)^3-bar d:=by unfold N;ring
      have HH:=quad_unit (bar d) (bar Z) (-1) 0 (by rw [HN];exact isUnit_iff_ne_zero.mpr hB)
      have HE:quad (bar Z) (-1) 0=C (bar Z)-X:=by simp [quad,map_neg];ring
      rw [HE] at HH
      exact HH
  obtain ⟨r,s,rs⟩:=padic_monic_unit_norm F B A (monic_X_pow_sub_C _ (by decide)) Hsep hA h2 Hbeta
  let f:=cubicFieldMap d
  have H:=congrArg f rs
  change f (r^2+AdjoinRoot.of (cubicP d) A*s^2)=f (AdjoinRoot.mk (cubicP d) (C C0*(C Z-X))) at H
  rw [map_add,map_mul,map_pow,map_pow,cubicFieldMap_of] at H
  rw [map_mul (AdjoinRoot.mk (cubicP d)),map_sub (AdjoinRoot.mk (cubicP d)),AdjoinRoot.mk_C,AdjoinRoot.mk_C] at H
  rw [show AdjoinRoot.mk (cubicP d) X=AdjoinRoot.root (cubicP d) from rfl,map_mul,map_sub,cubicFieldMap_of,cubicFieldMap_of,cubicFieldMap_root] at H
  refine ⟨⟨f r,f s⟩,?_⟩
  ext
  · simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg]
    change (f r)*(f r)+AdjoinRoot.of (cubicP (d:KP)) (A:KP)*(f s)*(f s)=_
    rw [←pow_two,mul_assoc,←pow_two]
    exact H
  · simp [beta,im_mul,re_star,im_star] <;> ring
#print axioms actual_unit_beta_seed
end D5PadicUnitBetaSeed

