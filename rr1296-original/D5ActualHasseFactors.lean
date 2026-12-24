import D5ActualHasseCRT
namespace D5ActualHasseFactors
open Polynomial D5ResidueCubic D5NormCoeffExact QuadraticAlgebra D5SixNormBridge
open D5ActualHasseCRT D5OuterLocalBridge UniqueFactorizationMonoid
variable {K:Type*}[Field K]
/-- Every factor is an actual monic irreducible factor of the actual
    cubic, derived automatically; no supplied factorization premise. -/
theorem actual_factor_norm (d A C0 Z:K)(hd:d≠0)(h3:(3:K)≠0)
    (h:∀ f:Polynomial K,Irreducible f→f.Monic→f∣cub d→
      ∃ a b:AdjoinRoot f,a^2+AdjoinRoot.mk f (C A)*b^2=AdjoinRoot.mk f (C C0*(C Z-X))):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  classical
  have hm:(cub d).Monic:=monic_X_pow_sub_C d (by decide)
  have hn:(cub d)≠0:=hm.ne_zero
  have hnodup:(normalizedFactors (cub d)).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hn).1 (cub_separable d hd h3).squarefree
  let S:Finset (Polynomial K):=(normalizedFactors (cub d)).toFinset
  let f:S→Polynomial K:=fun i=>i
  have hprod:∏ i,f i=cub d:=by
    change (∏ i:S,(i:Polynomial K))=cub d
    have heq:=Finset.prod_coe_sort S (fun x:Polynomial K=>x)
    rw [heq]
    change ∏ i∈S,i=cub d
    have H:S.val=normalizedFactors (cub d):=by
      simp [S,Multiset.toFinset_val,hnodup.dedup]
    change S.prod id=cub d
    rw [←Finset.prod_val S,H]
    simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors (cub d)
  have hfactor (i:S):Irreducible (f i) ∧ (f i).Monic ∧ f i∣cub d:=by
    apply (Polynomial.mem_normalizedFactors_iff hn).1
    exact Multiset.mem_toFinset.mp i.property
  have hc:Pairwise fun i j=>IsCoprime (f i) (f j):=by
    intro i j hij
    obtain ⟨hi,hmi,_⟩:=hfactor i
    obtain ⟨hj,hmj,_⟩:=hfactor j
    apply isCoprime_of_irreducible_dvd (fun H=>hi.ne_zero H.1)
    intro z hz hzi hzj
    have HA:Associated (f i) (f j):=(hz.associated_of_dvd hi hzi).symm.trans (hz.associated_of_dvd hj hzj)
    have H:=eq_of_monic_of_associated hmi hmj HA
    exact hij (Subtype.ext H)
  apply norm_CRT d A C0 Z f hprod hc
  intro i
  obtain ⟨hi,hmi,hdi⟩:=hfactor i
  exact h _ hi hmi hdi

#print axioms actual_factor_norm
end D5ActualHasseFactors

