import D5RayIdealSplit
namespace D5RayModulusCoprime
open NumberField
open scoped NumberField
variable {K:Type*}[Field K][NumberField K]
/-- An integer modulus divisible only by primes of S is coprime to the
actual ideal factor J whose absolute norm avoids S. -/
theorem coprime_modulus (J:Ideal (𝓞 K))(m:ℤ)(S:Finset ℕ)
    (hM:∀p:ℕ,p.Prime→p∣m.natAbs→p∈S)
    (hJ:∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm):
    IsCoprime J (Ideal.span {(m:𝓞 K)}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra HH
  obtain ⟨P,hP,hLe⟩:=Ideal.exists_le_maximal (J⊔Ideal.span {(m:𝓞 K)}) HH
  letI := hP
  obtain ⟨p,e,he,_,hp,hN⟩:=Ideal.exists_prime_and_absNorm_eq_pow P
  have hpD:p∣P.absNorm:=by rw [hN];exact dvd_pow_self p he.ne'
  have hpJ:p∣J.absNorm:=hpD.trans (Ideal.absNorm_dvd_absNorm_of_le (le_trans le_sup_left hLe))
  have hPm:P.absNorm∣(Ideal.span ({(m:𝓞 K)}:Set (𝓞 K))).absNorm:=
    Ideal.absNorm_dvd_absNorm_of_le (le_trans le_sup_right hLe)
  have hpM:=hpD.trans hPm
  rw [Ideal.absNorm_span_singleton,←show algebraMap ℤ (𝓞 K) m=(m:𝓞 K) from map_intCast _ _,Algebra.norm_algebraMap,Int.natAbs_pow] at hpM
  exact hJ p hp (hM p hp (hp.dvd_of_dvd_pow hpM)) hpJ
#print axioms coprime_modulus
end D5RayModulusCoprime
