import D5RayLocalCongruence
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
namespace D5RayIdealSplit
open NumberField UniqueFactorizationMonoid
open scoped NumberField
variable {K:Type*}[Field K][NumberField K]
theorem prime_dvd_product (p:ℕ)(hp:p.Prime)(s:Multiset (Ideal (𝓞 K))):
    p∣s.prod.absNorm ↔ ∃Q∈s,p∣Q.absNorm:=by
  induction s using Multiset.induction with
  | empty=>simp [hp.not_dvd_one]
  | cons a s ih=>simp [Multiset.prod_cons,map_mul,hp.dvd_mul,ih]
theorem factor_unique_rational_prime (I Q:Ideal (𝓞 K))(hQ:Q∈normalizedFactors I)
    (p q:ℕ)(hp:p.Prime)(hq:q.Prime)(hpQ:p∣Q.absNorm)(hqQ:q∣Q.absNorm):p=q:=by
  have hPrime:Prime Q:=prime_of_normalized_factor Q hQ
  haveI : Q.IsMaximal:=(Ideal.isPrime_of_prime hPrime).isMaximal hPrime.ne_zero
  obtain ⟨r,e,he,_,hr,hN⟩:=Ideal.exists_prime_and_absNorm_eq_pow Q
  rw [hN] at hpQ hqQ
  have H1:p=r:=(Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow hpQ)
  have H2:q=r:=(Nat.prime_dvd_prime_iff_eq hq hr).1 (hq.dvd_of_dvd_pow hqQ)
  exact H1.trans H2.symm
/-- Split the actual old ideal into its S-supported and prime-to-S
factors, by the Dedekind ideal's normalized factors. No existence of
these two ideals is assumed. -/
theorem split_support (old:Ideal (𝓞 K))(hOld:old≠⊥)(S:Finset ℕ):
    ∃I J:Ideal (𝓞 K),old=I*J ∧
      (∀p:ℕ,p.Prime→p∣I.absNorm→p∈S) ∧
      (∀p:ℕ,p.Prime→p∈S→¬p∣J.absNorm):=by
  classical
  let pred (Q:Ideal (𝓞 K)):Prop:=∃p∈S,p.Prime∧p∣Q.absNorm
  let s:=normalizedFactors old
  let I:Ideal (𝓞 K):=(s.filter pred).prod
  let J:Ideal (𝓞 K):=(s.filter (fun Q=>¬pred Q)).prod
  have hIJ:old=I*J:=by
    unfold I J
    rw [←Multiset.prod_add,Multiset.filter_add_not]
    exact (Ideal.prod_normalizedFactors_eq_self hOld).symm
  refine ⟨I,J,hIJ,?_,?_⟩
  · intro p hp hpI
    obtain ⟨Q,hQ,hpQ⟩:=(prime_dvd_product p hp (s.filter pred)).1 hpI
    obtain ⟨hQs,hpred⟩:=Multiset.mem_filter.1 hQ
    obtain ⟨q,hqS,hq,hqQ⟩:=hpred
    have heq:=factor_unique_rational_prime old Q hQs p q hp hq hpQ hqQ
    simpa [heq] using hqS
  · intro p hp hpS hJ
    obtain ⟨Q,hQ,hpQ⟩:=(prime_dvd_product p hp (s.filter (fun Q=>¬pred Q))).1 hJ
    exact (Multiset.mem_filter.1 hQ).2 ⟨p,hpS,hp,hpQ⟩
#print axioms prime_dvd_product
#print axioms factor_unique_rational_prime
#print axioms split_support
end D5RayIdealSplit
