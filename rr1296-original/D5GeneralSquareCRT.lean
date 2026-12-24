import D5EvenValNorm
namespace D5GeneralSquareCRT
open Polynomial D5GeneralResidueNorm UniqueFactorizationMonoid
variable {K:Type*}[Field K][Finite K]

/-- Factorwise square units lift to the actual monic separable
    polynomial quotient, including the degree-two companion. -/
theorem poly_factor_square (P q:Polynomial K)(hm:P.Monic)(hs:P.Separable)
    (h:∀ f:Polynomial K,Irreducible f→f.Monic→f∣P→
      ∃ a:AdjoinRoot f,IsUnit a∧a^2=AdjoinRoot.mk f q):
    ∃ a:AdjoinRoot P,IsUnit a∧a^2=AdjoinRoot.mk P q:=by
  classical
  have hn:P≠0:=hm.ne_zero
  have hnodup:(normalizedFactors P).Nodup:=
    (squarefree_iff_nodup_normalizedFactors hn).1 hs.squarefree
  let S:Finset (Polynomial K):=(normalizedFactors P).toFinset
  let f:S→Polynomial K:=fun i=>i
  have hp:∏ i,f i=P:=by
    change (∏ i:S,(i:Polynomial K))=P
    have heq:=Finset.prod_coe_sort S (fun x:Polynomial K=>x)
    rw [heq]
    change ∏ i∈S,i=P
    have H:S.val=normalizedFactors P:=by simp [S,Multiset.toFinset_val,hnodup.dedup]
    change S.prod id=P
    rw [←Finset.prod_val S,H]
    simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors P
  have hfactor (i:S):Irreducible (f i) ∧ (f i).Monic ∧ f i∣P:=by
    apply (Polynomial.mem_normalizedFactors_iff hn).1
    exact Multiset.mem_toFinset.mp i.property
  have hcop:Pairwise fun i j=>IsCoprime (f i) (f j):=by
    intro i j hij
    obtain ⟨hi,hmi,_⟩:=hfactor i
    obtain ⟨hj,hmj,_⟩:=hfactor j
    apply isCoprime_of_irreducible_dvd (fun H=>hi.ne_zero H.1)
    intro z hz hzi hzj
    have HA:Associated (f i) (f j):=(hz.associated_of_dvd hi hzi).symm.trans (hz.associated_of_dvd hj hzj)
    have E:=eq_of_monic_of_associated hmi hmj HA
    exact hij (Subtype.ext E)
  have H:∀ i:S,∃ a:AdjoinRoot (f i),IsUnit a∧a^2=AdjoinRoot.mk (f i) q:=by
    intro i
    obtain ⟨hi,hmi,hdi⟩:=hfactor i
    exact h _ hi hmi hdi
  choose a ha hs' using H
  let e:=polyCRT P f hp hcop
  refine ⟨e.symm a,(Pi.isUnit_iff.mpr ha).map e.symm.toRingHom,e.injective ?_⟩
  rw [map_pow,e.apply_symm_apply]
  ext i
  exact (hs' i).trans (polyCRT_mk P f hp hcop q i).symm

#print axioms poly_factor_square
end D5GeneralSquareCRT

