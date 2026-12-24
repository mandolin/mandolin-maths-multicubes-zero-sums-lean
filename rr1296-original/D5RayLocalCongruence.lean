import D5RayPrincipalCorrection
import Mathlib.RingTheory.Localization.AtPrime.Basic
namespace D5RayLocalCongruence
open NumberField D5RayPrincipalCorrection
open scoped NumberField nonZeroDivisors
variable {K:Type*}[Field K][NumberField K]
/-- Denominator ideal of an actual fraction ξ. Membership means exactly
that the product by the denominator lies in the ring of integers. -/
def denIdeal (ξ:K):Ideal (𝓞 K) where
  carrier:={b|∃z:𝓞 K,(z:K)=(b:K)*ξ}
  zero_mem':=⟨0,by simp⟩
  add_mem':=by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by change (x:K)+(y:K) = ((a:K)+(b:K))*ξ;rw [hx,hy,add_mul]⟩
  smul_mem':=by
    rintro a b ⟨x,hx⟩
    exact ⟨a*x,by change (a:K)*(x:K)=((a:K)*(b:K))*ξ;rw [hx,mul_assoc]⟩
/-- If ξ has an integral local representative at every maximal ideal
containing the actual modulus, its denominator ideal is comaximal to
the modulus. A single b≡1 mod m is then an admissible denominator at
all of them simultaneously. -/
theorem common_denominator (ξ:K)(m:ℤ)
    (hLocal:∀P:Ideal (𝓞 K),P.IsMaximal→(m:𝓞 K)∈P→
      ∃b z:𝓞 K,b∉P∧(z:K)=(b:K)*ξ):
    ∃b z v:𝓞 K,(z:K)=(b:K)*ξ∧b+(m:𝓞 K)*v=1:=by
  let I:=denIdeal ξ
  let J:Ideal (𝓞 K):=Ideal.span {(m:𝓞 K)}
  have Htop:I⊔J=⊤:=by
    by_contra H
    obtain ⟨P,hP,hLe⟩:=Ideal.exists_le_maximal (I⊔J) H
    have hm:(m:𝓞 K)∈P:=hLe (Ideal.mem_sup_right (Ideal.subset_span (by simp [J])))
    obtain ⟨b,z,hb,hz⟩:=hLocal P hP hm
    have hbi:b∈I:=⟨z,hz⟩
    exact hb (hLe (Ideal.mem_sup_left hbi))
  have H1:(1:𝓞 K)∈I⊔J:=by rw [Htop];trivial
  obtain ⟨b,hb,r,hr,H⟩:=Submodule.mem_sup.mp H1
  obtain ⟨z,hz⟩:=(show b∈denIdeal ξ from hb)
  obtain ⟨v,hv⟩:=Ideal.mem_span_singleton.mp hr
  exact ⟨b,z,v,hz,by rw [←hv];exact H⟩
/-- Turn the local ray-class congruence (eta-1)/m integral at all
modulus primes into the exact global integral fraction a/b congruence.
This is the actual gluing needed for the original lattice proof. -/
theorem local_ray_fraction (η:K)(m:ℤ)(hm:m≠0)
    (hLocal:∀P:Ideal (𝓞 K),P.IsMaximal→(m:𝓞 K)∈P→
      ∃b z:𝓞 K,b∉P∧(z:K)=(b:K)*((η-1)/(m:K))):
    ∃a b z v:𝓞 K,η*(b:K)=(a:K)∧a-b=(m:𝓞 K)*z∧b+(m:𝓞 K)*v=1:=by
  obtain ⟨b,z,v,hz,hB⟩:=common_denominator ((η-1)/(m:K)) m hLocal
  let a:=b+(m:𝓞 K)*z
  refine ⟨a,b,z,v,?_,?_,hB⟩
  · have hmK:(m:K)≠0:=Int.cast_ne_zero.mpr hm
    change η*(b:K)=(b:K)+(m:K)*(z:K)
    rw [hz]
    field_simp
    ring
  · unfold a
    ring
variable (P:Ideal (𝓞 K))[P.IsPrime]
noncomputable def localToField : Localization.AtPrime P→+*K:=
  IsLocalization.lift (M:=P.primeCompl) (g:=algebraMap (𝓞 K) K)
    (fun x=>isUnit_iff_ne_zero.mpr (RingOfIntegers.coe_ne_zero_iff.mpr (fun H=>x.2 (by rw [H];exact P.zero_mem))))
theorem local_witness (ξ:K)(H:∃x:Localization.AtPrime P,localToField P x=ξ):
    ∃b z:𝓞 K,b∉P∧(z:K)=(b:K)*ξ:=by
  obtain ⟨x,hx⟩:=H
  obtain ⟨z,b,rfl⟩:=IsLocalization.exists_mk'_eq P.primeCompl x
  refine ⟨b,z,b.2,?_⟩
  exact (IsLocalization.lift_mk'_spec _ z ξ b).1 hx
#print axioms common_denominator
#print axioms local_ray_fraction
#print axioms local_witness
end D5RayLocalCongruence

