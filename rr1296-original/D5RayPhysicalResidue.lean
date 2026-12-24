import D5RayActualFrobPrime
import Mathlib.Data.ZMod.Basic
namespace D5RayPhysicalResidue
open NumberField D5RayActualFrobPrime D5CayleyDegree D5NormCoeffExact Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
variable {E L:Type*}[Field E][NumberField E][Field L][NumberField L][Algebra E L]
variable (Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 E)).IsMaximal]
/-- The actual d=-1/4 numerator recovers the exact normalized coefficient,
and 4 is automatically a unit in the original residue field. -/
theorem base_d (n:ℤ)(hnQ:(n:𝓞 L)∉Q)(a:𝓞 E)(ha:(a:E)=(n:E)*(-1/4:E)):
    (4:D5RayActualFrobPrime.F (E:=E) Q)*baseRes Q n a= -1:=by
  let P:=Q.under (𝓞 E)
  have hn:Ideal.Quotient.mk P (n:𝓞 E)≠0:=by
    intro h
    have HH:=Ideal.Quotient.eq_zero_iff_mem.mp h
    change algebraMap (𝓞 E) (𝓞 L) (n:𝓞 E)∈Q at HH
    apply hnQ
    simpa [map_intCast] using HH
  have H:(4:𝓞 E)*a= -(n:𝓞 E):=by
    apply RingOfIntegers.coe_injective
    rw [map_mul,map_ofNat,map_neg,map_intCast]
    change 4*(a:E)= -(n:E)
    rw [ha]
    ring
  have HH:=congrArg (Ideal.Quotient.mk P) H
  rw [map_mul,map_ofNat,map_neg] at HH
  unfold baseRes
  change 4*(Ideal.Quotient.mk P a/Ideal.Quotient.mk P (n:𝓞 E))= -1
  rw [←mul_div_assoc,HH,neg_div,div_self hn]
variable {B K:Type*}[Field B][Field K]
/-- For any transport of the base residue field, the original unnormalized
polynomial divides the mapped monic polynomial. -/
theorem original_divides (φ:B→+*K)(d:B)(hd:(4:B)*d= -1):
    (C (4:K)*X^3+1) ∣ (cubicP d).map φ:=by
  have H:4*φ d= -1:=by simpa [map_mul,map_neg,map_ofNat] using congrArg φ hd
  have h4:(4:K)≠0:=by intro h;rw [h,zero_mul] at H;exact (neg_ne_zero.mpr one_ne_zero) H.symm
  have Hd:φ d= -(4:K)⁻¹:=by
    apply (mul_left_cancel₀ h4)
    rw [H,mul_neg,mul_inv_cancel₀ h4]
  refine ⟨C ((4:K)⁻¹),?_⟩
  unfold cubicP
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,Hd,map_neg,sub_neg_eq_add]
  have H1:C ((4:K)⁻¹)*C (4:K)=1:=by rw [←map_mul,inv_mul_cancel₀ h4,map_one]
  calc
    _=X^3+C ((4:K)⁻¹):=rfl
    _=(C ((4:K)⁻¹)*C (4:K))*X^3+C ((4:K)⁻¹):=by rw [H1,one_mul]
    _=(C (4:K)*X^3+1)*C ((4:K)⁻¹):=by ring
/-- Actual original quotient target remains a unit square under coefficient
transport. In particular this applies to the unique F_p identification. -/
theorem transport_square (φ:B→+*K)(d c s:B)(hd:(4:B)*d= -1)
    (H:∃v:AdjoinRoot (cubicP d),IsUnit v∧v^2=AdjoinRoot.mk (cubicP d) (C c*(C s-X))):
    ∃v:AdjoinRoot (C (4:K)*X^3+1),IsUnit v∧v^2=
      AdjoinRoot.mk (C (4:K)*X^3+1) (C (φ c)*(C (φ s)-X)):=by
  let f:=AdjoinRoot.map φ (cubicP d) (C (4:K)*X^3+1) (original_divides φ d hd)
  obtain ⟨v,hu,hv⟩:=H
  refine ⟨f v,hu.map f,?_⟩
  rw [←map_pow,hv]
  simp only [map_mul,map_sub,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  unfold f
  simp only [AdjoinRoot.map_of,AdjoinRoot.map_root]
theorem prime_field_square {B:Type*}[Field B][Fintype B](p:ℕ)(hp:p.Prime)(hcard:Fintype.card B=p)
    (d c s:B)(hd:(4:B)*d= -1)
    (H:∃v:AdjoinRoot (cubicP d),IsUnit v∧v^2=AdjoinRoot.mk (cubicP d) (C c*(C s-X))):
    letI : Fact p.Prime:=⟨hp⟩
    let φ: B≃+*ZMod p:=(ZMod.ringEquivOfPrime B hp hcard).symm
    ∃v:AdjoinRoot (C (4:ZMod p)*X^3+1),IsUnit v∧v^2=
      AdjoinRoot.mk (C (4:ZMod p)*X^3+1) (C (φ c)*(C (φ s)-X)):=by
  letI : Fact p.Prime:=⟨hp⟩
  exact transport_square (ZMod.ringEquivOfPrime B hp hcard).symm.toRingHom d c s hd H
#print axioms base_d
#print axioms original_divides
#print axioms transport_square
#print axioms prime_field_square
end D5RayPhysicalResidue
