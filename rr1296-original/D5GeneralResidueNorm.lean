import D5FiniteQuadNorm
namespace D5GeneralResidueNorm
open Polynomial D5ResidueCubic UniqueFactorizationMonoid D5FiniteQuadNorm
variable {K:Type*}[Field K][Finite K]

noncomputable def polyCRT {ι:Type*}[Fintype ι](P:Polynomial K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=P)(hc:Pairwise fun i j=>IsCoprime (f i) (f j)) :
    AdjoinRoot P ≃+* (∀ i,AdjoinRoot (f i)) := by
  let I:ι→Ideal (Polynomial K):=fun i=>Ideal.span {f i}
  have hI:Pairwise (fun i j=>IsCoprime (I i) (I j)):=fun i j h=> (Ideal.isCoprime_span_singleton_iff _ _).2 (hc h)
  have heq:Ideal.span {P}=⨅ i,I i:=by
    rw [←hprod,←Ideal.iInf_span_singleton (fun i j h=>hc h)]
  exact (Ideal.quotEquivOfEq heq).trans (Ideal.quotientInfRingEquivPiQuotient I hI)

theorem polyCRT_mk {ι:Type*}[Fintype ι](P:Polynomial K)(f:ι→Polynomial K)
    (hprod:∏ i,f i=P)(hc:Pairwise fun i j=>IsCoprime (f i) (f j))
    (p:Polynomial K)(i:ι):
    polyCRT P f hprod hc (AdjoinRoot.mk P p) i=AdjoinRoot.mk (f i) p:=rfl

/-- Simultaneous binary norm in the actual separable cubic residue
    algebra. Factor fields can be inert or split in the quadratic
    extension; no assumption of a common splitting field. -/
theorem actual_poly_residue_norm (P:Polynomial K)(A:K)(hm:P.Monic)(hs:P.Separable)(ha:A≠0)(h2:(2:K)≠0)
    (p:Polynomial K):
    ∃ r s:AdjoinRoot P,
      r^2+AdjoinRoot.of P A*s^2=AdjoinRoot.mk P p :=by
  classical
  have hn:P≠0:=hm.ne_zero
  have hnodup:(normalizedFactors P).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hn).1 hs.squarefree
  let S:Finset (Polynomial K):=(normalizedFactors P).toFinset
  let f:S→Polynomial K := fun i=>i
  have hprod:∏ i,f i=P:=by
    change (∏ i:S,(i:Polynomial K))=P
    have heq := Finset.prod_coe_sort S (fun x:Polynomial K=>x)
    rw [heq]
    change ∏ i∈S,i = P
    have H: S.val=normalizedFactors P:=by
      simp [S,Multiset.toFinset_val,hnodup.dedup]
    change S.prod id = P
    rw [←Finset.prod_val S, H]
    simpa [hm.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors P
  have hfactor (i:S):Irreducible (f i) ∧ (f i).Monic ∧ f i∣P:=by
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
  let e:=polyCRT P f hprod hc
  refine ⟨e.symm r,e.symm s,e.injective ?_⟩
  rw [map_add,map_mul,map_pow,map_pow,e.apply_symm_apply,e.apply_symm_apply]
  ext i
  change (r i)^2+(e (AdjoinRoot.of P A) i)*(s i)^2=e (AdjoinRoot.mk P p) i
  have H1:e (AdjoinRoot.of P A) i=AdjoinRoot.of (f i) A:=polyCRT_mk P f hprod hc (C A) i
  rw [H1,polyCRT_mk]
  exact hnorm i

#print axioms actual_poly_residue_norm
end D5GeneralResidueNorm

