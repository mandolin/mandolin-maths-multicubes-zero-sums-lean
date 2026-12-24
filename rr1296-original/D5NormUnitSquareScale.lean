import D5PadicUnitBetaSeed
namespace D5NormUnitSquareScale
open Polynomial QuadraticAlgebra D5NormCoeffExact D5SixNormBridge D5OuterLocalBridge
variable {K:Type*}[Field K]
/-- Removing a square from the quadratic parameter preserves the exact
    original beta norm, with explicit corrected imaginary coefficient. -/
theorem square_scale (d A B c Z s:K)(hs:s≠0)(hA:A=B*s^2)
    (w:Six d B)(hw:w*star w=beta d B c Z):
    ∃ W:Six d A,W*star W=beta d A c Z:=by
  let e:=AdjoinRoot.of (cubicP d)
  have H:=congrArg QuadraticAlgebra.re hw
  simp only [beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg] at H
  have hS:e s*e s⁻¹=1:=by rw [←map_mul,mul_inv_cancel₀ hs,map_one]
  let W:Six d A:=⟨w.re,e s⁻¹*w.im⟩
  refine ⟨W,?_⟩
  ext
  · simp only [W,beta,re_mul,re_star,im_star,zero_mul,add_zero,mul_neg,neg_mul,neg_neg,hA,map_mul,map_pow]
    have HH:(e s*e s⁻¹)^2=1:=by rw [hS,one_pow]
    linear_combination H+(e B*w.im^2)*HH
  · simp [W,beta,re_star,im_star] <;> ring

variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
/-- Actual integral nonzero quadratic coefficient of even valuation
    is a p-adic unit times a nonzero square. -/
theorem padic_even_unit_square (A:ZP)(hA:A≠0)(hEven:Even A.valuation):
    ∃ B:ZP,IsUnit B ∧ ∃ s:KP,s≠0∧(A:KP)=(B:KP)*s^2:=by
  obtain ⟨k,hk⟩:=hEven
  let B:=((A.unitCoeff hA:ZPˣ):ZP)
  let s:KP:=(p:KP)^k
  have hs:s≠0:=pow_ne_zero _ (NeZero.ne _)
  refine ⟨B,Units.isUnit _,s,hs,?_⟩
  have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) (PadicInt.unitCoeff_spec hA)
  simp only [map_mul,map_pow,map_natCast] at H
  change (A:KP)=(B:KP)*(p:KP)^A.valuation at H
  rw [H,hk,pow_add]
  dsimp [s]
  ring

#print axioms square_scale
#print axioms padic_even_unit_square
end D5NormUnitSquareScale

