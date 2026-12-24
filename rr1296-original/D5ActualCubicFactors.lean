import D5ResidueCubic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Group.Pi.Units

namespace D5ActualCubicFactors
open Polynomial D5ResidueCubic UniqueFactorizationMonoid
variable {K:Type*}[Field K]

/-- Monic irreducible factors of the actual cubic. No external supplied
    factorization: use normalized factors of the polynomial itself. -/
theorem actual_factor_square_unit (d:K)(hd:d≠0)(h3:(3:K)≠0)(p:Polynomial K)
    (h:∀ f:Polynomial K,Irreducible f→f.Monic→f∣cub d→
      ∃ r:AdjoinRoot f,IsUnit r ∧ r^2=AdjoinRoot.mk f p) :
    ∃ r:AdjoinRoot (cub d),IsUnit r ∧ r^2=AdjoinRoot.mk (cub d) p :=by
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
  have hrs:∀ i:S,∃ r:AdjoinRoot (f i),IsUnit r ∧ r^2=AdjoinRoot.mk (f i) p:=by
    intro i
    obtain ⟨hi,hmi,hdi⟩:=hfactor i
    exact h (f i) hi hmi hdi
  choose r hu hr using hrs
  let e:=cubCRT d f hprod hc
  refine ⟨e.symm r,?_,e.injective ?_⟩
  · exact (Pi.isUnit_iff.mpr hu).map e.symm.toRingHom
  · rw [map_pow,e.apply_symm_apply]
    ext i
    exact (hr i).trans (cubCRT_mk d f hprod hc p i).symm

#print axioms actual_factor_square_unit
end D5ActualCubicFactors
