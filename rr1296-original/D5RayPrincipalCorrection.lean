import D5RayPrimeIdealNorm
import Mathlib.RingTheory.FractionalIdeal.Operations
namespace D5RayPrincipalCorrection
open NumberField FractionalIdeal
open scoped NumberField nonZeroDivisors
variable {K:Type*}[Field K][NumberField K]
abbrev O := 𝓞 K
abbrev FI := FractionalIdeal (𝓞 K)⁰ K
/-- Actual fractional-ideal correction from the one selected prime ideal.
No integrality of eta itself is assumed. The old principal ideal is
I*J and the same ray class supplies (eta)*J=P. This forces eta*wstar
to be integral and gives its exact principal ideal I*P. -/
theorem corrected_principal (wstar:𝓞 K)(I J P:Ideal (𝓞 K))(η:K)
    (hOld:Ideal.span ({wstar}:Set (𝓞 K))=I*J)
    (hEta:spanSingleton (𝓞 K)⁰ η*(J:FI (K:=K))=(P:FI (K:=K))):
    ∃w:𝓞 K,(w:K)=η*(wstar:K)∧
      Ideal.span ({w}:Set (𝓞 K))=I*P:=by
  have HOld:(spanSingleton (𝓞 K)⁰ (wstar:K):FI (K:=K))=(I:FI (K:=K))*(J:FI (K:=K)):=by
    rw [←coeIdeal_span_singleton, hOld, coeIdeal_mul]
  have H:(spanSingleton (𝓞 K)⁰ (η*(wstar:K)):FI (K:=K))=((I*P:Ideal (𝓞 K)):FI (K:=K)):=by
    rw [←spanSingleton_mul_spanSingleton,HOld,coeIdeal_mul]
    calc
      _=(I:FI (K:=K))*(spanSingleton (𝓞 K)⁰ η*(J:FI (K:=K))):=by ac_rfl
      _=_:=by rw [hEta]
  have Hmem:η*(wstar:K)∈((I*P:Ideal (𝓞 K)):FI (K:=K)):=by
    rw [←H]
    exact mem_spanSingleton_self (𝓞 K)⁰ _
  obtain ⟨w,_,hw⟩:=(mem_coeIdeal (𝓞 K)⁰).1 Hmem
  refine ⟨w,hw,?_⟩
  apply coeIdeal_injective (R:=𝓞 K) (K:=K)
  change (↑(Ideal.span ({w}:Set (𝓞 K))):FI (K:=K))=↑(I*P:Ideal (𝓞 K))
  rw [coeIdeal_span_singleton,hw,H]
/-- If the ray congruence of eta is represented by a/b, where b is
invertible modulo the original modulus m and a-b is a multiple of m,
then the two actual integral generators satisfy w-wstar in m O.
This preserves the actual same center, not just the ideal class. -/
theorem corrected_integral_congruence (w wstar a b u v z:𝓞 K)(m:ℤ)(η:K)
    (hw:(w:K)=η*(wstar:K))(hη:η*(b:K)=(a:K))
    (hA:a-b=(m:𝓞 K)*z)(hB:b*u+(m:𝓞 K)*v=1):
    ∃t:𝓞 K,w-wstar=(m:𝓞 K)*t:=by
  have Hb:b*(w-wstar)=(m:𝓞 K)*z*wstar:=by
    apply RingOfIntegers.coe_injective
    simp only [map_mul,map_sub,map_intCast]
    change (b:K)*((w:K)-(wstar:K))=(m:K)*(z:K)*(wstar:K)
    rw [hw]
    have H:=congrArg (algebraMap (𝓞 K) K) hA
    simp only [map_sub,map_mul,map_intCast] at H
    change (a:K)-(b:K)=(m:K)*(z:K) at H
    calc
      _=((η*(b:K))-(b:K))*(wstar:K):=by ring
      _=_:=by rw [hη,H]
  refine ⟨u*z*wstar+v*(w-wstar),?_⟩
  calc
    _=(b*u+(m:𝓞 K)*v)*(w-wstar):=by rw [hB,one_mul]
    _=u*(b*(w-wstar))+(m:𝓞 K)*v*(w-wstar):=by ring
    _=_:=by rw [Hb];ring
/-- The exact principal correction and congruence both hold for one
corrected integral element from the same selected prime. -/
theorem same_prime_integral (wstar:𝓞 K)(I J P:Ideal (𝓞 K))(η:K)
    (a b u v z:𝓞 K)(m:ℤ)
    (hOld:Ideal.span ({wstar}:Set (𝓞 K))=I*J)
    (hEta:spanSingleton (𝓞 K)⁰ η*(J:FI (K:=K))=(P:FI (K:=K)))
    (hη:η*(b:K)=(a:K))(hA:a-b=(m:𝓞 K)*z)(hB:b*u+(m:𝓞 K)*v=1):
    ∃w t:𝓞 K,(w:K)=η*(wstar:K)∧Ideal.span ({w}:Set (𝓞 K))=I*P∧
      w-wstar=(m:𝓞 K)*t:=by
  obtain ⟨w,hw,hW⟩:=corrected_principal wstar I J P η hOld hEta
  obtain ⟨t,ht⟩:=corrected_integral_congruence w wstar a b u v z m η hw hη hA hB
  exact ⟨w,t,hw,hW,ht⟩
#print axioms corrected_principal
#print axioms corrected_integral_congruence
#print axioms same_prime_integral
end D5RayPrincipalCorrection

