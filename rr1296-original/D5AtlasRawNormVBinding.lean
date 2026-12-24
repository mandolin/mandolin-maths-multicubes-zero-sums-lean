import D5AtlasRawCubicRatio
import D5OuterLocalBridge
import D5ActualGuard
namespace D5AtlasRawNormVBinding
open D5AtlasRawCubicRatio D5ActualGuard D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge
open Polynomial QuadraticAlgebra
variable {K:Type*}[Field K]
theorem physical_normV (d A:K)(x:V6 K):
    mkSix d A x*star (mkSix d A x)=QuadraticAlgebra.C
      (AdjoinRoot.mk (cubicP d) (quad (normV d A x 0) (normV d A x 1) (normV d A x 2))):=by
  unfold mkSix
  ext
  · simp only [re_mul,im_star,re_star,zero_mul,add_zero,re_C,mul_neg,mul_neg,neg_mul,neg_neg]
    rw [←pow_two,mul_assoc,←pow_two,mk_quad_square,mk_quad_square]
    change AdjoinRoot.mk _ _ + AdjoinRoot.mk _ (Polynomial.C A) * AdjoinRoot.mk _ _=_
    rw [←map_mul,←map_add]
    congr 1
    simp [normV,mulV,rV,iV,quad,map_add,map_mul,Pi.add_apply,map_ofNat]
    ring
  · simp only [im_mul,im_star,re_star,zero_mul,add_zero,im_C,mul_neg]
    ring
theorem beta_coords (d A C0 Z:K):
    beta d A C0 Z=QuadraticAlgebra.C (AdjoinRoot.mk (cubicP d) (quad (C0*Z) (-C0) 0)):=by
  ext
  · unfold beta
    change AdjoinRoot.mk _ (Polynomial.C C0)*(AdjoinRoot.mk _ (Polynomial.C Z)-AdjoinRoot.mk _ X)=_
    rw [←map_sub,←map_mul]
    congr 1
    simp [quad,map_neg,map_mul]
    ring
  · simp [beta]
theorem beta_equiv (d A C0 Z:K)(x:V6 K):
    mkSix d A x*star (mkSix d A x)=beta d A C0 Z↔normV d A x=![C0*Z,-C0,0]:=by
  rw [physical_normV,beta_coords]
  constructor
  · intro H
    have E:=congrArg (fun t:Six d A=>t.re) H
    obtain ⟨H0,H1,H2⟩:=mk_quad_inj _ _ _ _ _ _ _ E
    funext i;fin_cases i <;> assumption
  · intro H
    simp [H]
theorem det_beta (d C0 Z:K):detV d (![C0*Z,-C0,0]:V3 K)=C0^3*(Z^3-d):=by
  simp [detV]
  ring
#print axioms physical_normV
#print axioms beta_coords
#print axioms beta_equiv
#print axioms det_beta
end D5AtlasRawNormVBinding


