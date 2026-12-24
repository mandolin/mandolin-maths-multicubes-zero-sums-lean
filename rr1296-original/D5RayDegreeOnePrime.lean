import D5RayFixedClassPrime
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
namespace D5RayDegreeOnePrime
open D5RayFixedClassPrime D5RayActualGroup D5RayActualFrobPrime D5RayExactPrimeField D5RayTransportCommonField D5RayNumberFieldLifts NumberField Polynomial
open scoped NumberField
attribute [local instance] Ideal.Quotient.field
variable {E M R L:Type*}[Field E][NumberField E][Field M][CharZero M][Field R][Field L][NumberField L]
  [Algebra E M][Algebra E R][Algebra E L][Algebra M L][Algebra R L]
  [IsScalarTower E M L][IsScalarTower E R L][Normal E M][Normal E R][Normal E L]
/-- The actual degree-one ideal norm is the cardinal of the base field.
The denominator guard follows from the rational prime not dividing the
fixed integer n. Both refer to the very same prime ideal Q. -/
theorem degree_one_avoid (Q:Ideal (𝓞 L))[(Q.under (𝓞 E)).IsMaximal]
    (p:ℕ)(hp:p.Prime)(hNorm:(Q.under (𝓞 E)).absNorm=p)
    (n:ℤ)(hn:¬(p:ℤ)∣n):(n:𝓞 L)∉Q:=by
  let P:=Q.under (𝓞 E)
  haveI : Finite (F (E:=E) Q):=(Ideal.absNorm_ne_zero_iff P).1 (by rw [hNorm];exact hp.ne_zero)
  letI := Fintype.ofFinite (F (E:=E) Q)
  have hc:Fintype.card (F (E:=E) Q)=p:=by rw [←Nat.card_eq_fintype_card];exact hNorm
  let φ: F (E:=E) Q≃+*ZMod p:=(ZMod.ringEquivOfPrime _ hp hc).symm
  intro H
  have H0:(n:𝓞 E)∈P:=by
    change algebraMap (𝓞 E) (𝓞 L) (n:𝓞 E)∈Q
    simpa [map_intCast] using H
  have H1:Ideal.Quotient.mk P (n:𝓞 E)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr H0
  have H2: (n:ZMod p)=0:=by simpa [map_intCast] using congrArg φ H1
  exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 H2)
/-- Degree-one ray prime selected from the single prepared Frobenius
class yields the ray restriction AND the exact rational original residue
square, using physical original c=u/v,s=j/k instead of a scaled value.
Only the existence of this prime/class (Chebotarev) and the Artin
isomorphism used during preparation are external. -/
theorem degree_one_rational_square (D:Data E M)(ray:Aut E R)(w:Prepared (L:=L) D ray)
    (u v j k:ℤ)(hv:v≠0)(hk:k≠0)
    (hc:D.c=(u:E)/(v:E))(hs:D.s=(j:E)/(k:E))
    (g:Aut E L)(Q:Ideal (𝓞 L))[Q.IsMaximal][(Q.under (𝓞 E)).IsMaximal]
    (p:ℕ)(hp:p.Prime)(hNorm:(Q.under (𝓞 E)).absNorm=p)
    (hn:¬(p:ℤ)∣w.n)(hvP:¬(p:ℤ)∣v)(hkP:¬(p:ℤ)∣k)
    (Hf:(RingOfIntegers.mapAlgHom (k:=E) (g*w.k*g⁻¹)).IsArithFrobAt Q):
    letI : Fact p.Prime:=⟨hp⟩
    (AlgEquiv.restrictNormalHom R) (g*w.k*g⁻¹)=ray ∧
    ∃z:AdjoinRoot (C (4:ZMod p)*X^3+1),IsUnit z∧z^2=
      AdjoinRoot.mk (C (4:ZMod p)*X^3+1)
        (C ((u:ZMod p)/(v:ZMod p))*(C ((j:ZMod p)/(k:ZMod p))-X)):=by
  letI : Fact p.Prime:=⟨hp⟩
  have hnQ:=degree_one_avoid Q p hp hNorm w.n hn
  let P:=Q.under (𝓞 E)
  haveI : Finite (F (E:=E) Q):=(Ideal.absNorm_ne_zero_iff P).1 (by rw [hNorm];exact hp.ne_zero)
  letI := Fintype.ofFinite (F (E:=E) Q)
  have hcard:Fintype.card (F (E:=E) Q)=p:=by rw [←Nat.card_eq_fintype_card];exact hNorm
  let φ: F (E:=E) Q≃+*ZMod p:=(ZMod.ringEquivOfPrime _ hp hcard).symm
  have hvF:(v:F (E:=E) Q)≠0:=by
    intro h
    apply hvP
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd v p).1
    simpa [map_intCast] using congrArg φ h
  have hkF:(k:F (E:=E) Q)≠0:=by
    intro h
    apply hkP
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1
    simpa [map_intCast] using congrArg φ h
  have HA:(w.a 1:E)=(w.n:E)*((u:E)/(v:E)):=by rw [w.ha];change (w.n:E)*D.c=_;rw [hc]
  have HS:(w.a 2:E)=(w.n:E)*((j:E)/(k:E)):=by rw [w.ha];change (w.n:E)*D.s=_;rw [hs]
  have HC:=base_rational Q w.n u v hnQ hv _ HA hvF
  have Hs:=base_rational Q w.n j k hnQ hk _ HS hkF
  obtain ⟨HR,z,hu,HZ⟩:=selected_prime D ray w g Q hnQ p hp hcard Hf
  refine ⟨HR,z,hu,?_⟩
  change z^2=AdjoinRoot.mk (C (4:ZMod p)*X^3+1)
    (C (φ (baseRes Q w.n (w.a 1)))*(C (φ (baseRes Q w.n (w.a 2)))-X)) at HZ
  simpa [HC,Hs,map_div₀,map_intCast] using HZ
#print axioms degree_one_avoid
#print axioms degree_one_rational_square
end D5RayDegreeOnePrime
