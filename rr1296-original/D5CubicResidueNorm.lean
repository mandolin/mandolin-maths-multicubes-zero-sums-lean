import D5FiniteQuadNorm
namespace D5CubicResidueNorm
open Polynomial D5ResidueCubic UniqueFactorizationMonoid D5FiniteQuadNorm
variable {K:Type*}[Field K][Finite K]

/-- Simultaneous binary norm in the actual separable cubic residue
    algebra. Factor fields can be inert or split in the quadratic
    extension; no assumption of a common splitting field. -/
theorem actual_cubic_residue_norm (d A:K)(hd:d≠0)(ha:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (p:Polynomial K):
    ∃ r s:AdjoinRoot (cub d),
      r^2+AdjoinRoot.of (cub d) A*s^2=AdjoinRoot.mk (cub d) p :=by
  classical
  have hm:(cub d).Monic:=monic_X_pow_sub_C d (by decide)
  have hn:(cub d)≠0:=hm.ne_zero
  have hnodup:(normalizedFactors (cub d)).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hn).1 (cub_separable d hd h3).squarefree
  let S:Finset (Polynomial K):=(normalizedFactors (cub d)).toFinset
  let f:S→Polynomial K := fun i=>i
  have hprod:∏ i,f i=cub d:=by
    change (∏ i:S,(i:Polynomial K))=cub d
    have heq := Finset.prod_coe_sort S (fun x:Polynomial K=>x)
    rw [heq]
    change ∏ i∈S,i = cub d
    have H: S.val=normalizedFactors (cub d):=by
      simp [S,Multiset.toFinset_val,hnodup.dedup]
    change S.prod id = cub d
    rw [←Finset.prod_val S, H]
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
  have hrs:∀ i:S,∃ r s:AdjoinRoot (f i),
      r^2+AdjoinRoot.of (f i) A*s^2=AdjoinRoot.mk (f i) p:=by
    intro i
    obtain ⟨hi,hmi,_⟩:=hfactor i
    letI:Fact (Irreducible (f i)):=⟨hi⟩
    let e:AdjoinRoot (f i)≃ₗ[K] (Fin (f i).natDegree→K):=(AdjoinRoot.powerBasisAux' hmi).equivFun
    letI : Finite (AdjoinRoot (f i)):=Finite.of_injective e e.injective
    have hA:AdjoinRoot.of (f i) A≠0:=by
      exact (_root_.map_ne_zero (AdjoinRoot.of (f i))).2 ha
    have h2':(2:AdjoinRoot (f i))≠0:=by
      simpa only [map_ofNat] using ((_root_.map_ne_zero (AdjoinRoot.of (f i))).2 h2)
    exact finite_quad_norm (AdjoinRoot.of (f i) A) (AdjoinRoot.mk (f i) p) hA h2'
  choose r s hnorm using hrs
  let e:=cubCRT d f hprod hc
  refine ⟨e.symm r,e.symm s,e.injective ?_⟩
  rw [map_add,map_mul,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply]
  ext i
  change (r i)^2+(e (AdjoinRoot.of (cub d) A) i)*(s i)^2=e (AdjoinRoot.mk (cub d) p) i
  have H1:e (AdjoinRoot.of (cub d) A) i=AdjoinRoot.of (f i) A:=cubCRT_mk d f hprod hc (C A) i
  rw [H1,cubCRT_mk]
  exact hnorm i

#print axioms actual_cubic_residue_norm
end D5CubicResidueNorm
