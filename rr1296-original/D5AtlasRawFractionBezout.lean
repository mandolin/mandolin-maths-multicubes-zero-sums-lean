import D5AtlasRawListBezout
import Mathlib.RingTheory.Localization.FractionRing
namespace D5AtlasRawFractionBezout
open Polynomial
variable {R K:Type}[CommRing R][IsDomain R][Field K][Algebra R K][IsFractionRing R K]
variable {ι:Type}[Fintype ι]
theorem clear_fraction_poly (f:K[X]):∃ D:R,D≠0∧∃ g:R[X],
    map (algebraMap R K) g=C (algebraMap R K D)*f:=by
  induction f using Polynomial.induction_on with
  | C a =>
    obtain ⟨u,v,hv,ha⟩:=IsFractionRing.div_surjective R a
    have hv0:v≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hv
    have Hv:algebraMap R K v≠0:=fun E=>hv0 (IsFractionRing.injective R K (by simpa using E))
    refine ⟨v,hv0,C u,?_⟩
    rw [map_C,←C_mul,←ha]
    congr 1
    field_simp
  | add f h ihf ihh =>
    obtain ⟨D,hD,g,hg⟩:=ihf
    obtain ⟨E,hE,k,hk⟩:=ihh
    refine ⟨D*E,mul_ne_zero hD hE,C E*g+C D*k,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,hg,hk,map_mul,C_mul]
    ring
  | monomial n a ih =>
    obtain ⟨D,hD,g,hg⟩:=ih
    refine ⟨D,hD,g*X,?_⟩
    rw [Polynomial.map_mul,map_X,hg,pow_succ]
    ring

theorem fraction_list_bezout (f:ι→R[X])
    (h:∀ t:AlgebraicClosure K,∃ i,
      eval₂ ((algebraMap K (AlgebraicClosure K)).comp (algebraMap R K)) t (f i)≠0):
    ∃ g:ι→K[X],∑ i,g i*map (algebraMap R K) (f i)=1:=by
  classical
  let q:ι→K[X]:=fun i=>map (algebraMap R K) (f i)
  let I:Ideal K[X]:=Ideal.span (Set.range q)
  let d:K[X]:=Submodule.IsPrincipal.generator I
  have HI:Ideal.span ({d}:Set K[X])=I:=Ideal.span_singleton_generator I
  have hdvd(i:ι):d∣q i:=by
    apply Ideal.mem_span_singleton.mp
    rw [HI]
    exact Ideal.subset_span ⟨i,rfl⟩
  have hd:d≠0:=by
    intro E
    obtain ⟨i,H⟩:=h 0
    have Hq:q i=0:=by
      have hd:=hdvd i
      rw [E,zero_dvd_iff] at hd
      exact hd
    have HF:f i=0:=(Polynomial.map_eq_zero_iff (IsFractionRing.injective R K)).1 Hq
    exact H (by rw [HF,eval₂_zero])
  have hdeg:d.natDegree=0:=by
    by_contra E
    let L:=AlgebraicClosure K
    let g:K→+*L:=algebraMap K L
    have hdmap:map g d≠0:=(Polynomial.map_ne_zero_iff g.injective).2 hd
    have hn:(map g d).natDegree≠0:=by rw [natDegree_map_eq_of_injective g.injective];exact E
    have Hdeg:(map g d).degree≠0:=by rw [degree_eq_natDegree hdmap];exact_mod_cast hn
    obtain ⟨t,ht⟩:=IsAlgClosed.exists_root _ Hdeg
    obtain ⟨i,Hi⟩:=h t
    obtain ⟨a,ha⟩:=hdvd i
    have Hq:eval₂ g t (q i)=0:=by rw [ha,eval₂_mul,eval₂_eq_eval_map,ht,zero_mul]
    change eval₂ g t (map (algebraMap R K) (f i))=0 at Hq
    rw [eval₂_map] at Hq
    exact Hi Hq
  have hdunit:IsUnit d:=by
    rw [eq_C_of_natDegree_eq_zero hdeg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro E;apply hd;rw [eq_C_of_natDegree_eq_zero hdeg,E,C_0]))
  have Htop:I=⊤:=HI.symm.trans (Ideal.span_singleton_eq_top.2 hdunit)
  have H1:(1:K[X])∈Ideal.span (Set.range q):=by rw [show Ideal.span (Set.range q)=I from rfl,Htop];trivial
  obtain ⟨g,hg⟩:=Ideal.mem_span_range_iff_exists_fun.mp H1
  exact ⟨g,by simpa [q,smul_eq_mul] using hg⟩

/-- Over the universal coefficient ring R and its fraction field,
    geometric absence of common roots gives an identity with a
    nonzero coefficient-ring constant, usable after specialization. -/
theorem coefficient_list_bezout (f:ι→R[X])
    (h:∀ t:AlgebraicClosure K,∃ i,
      eval₂ ((algebraMap K (AlgebraicClosure K)).comp (algebraMap R K)) t (f i)≠0):
    ∃ g:ι→R[X],∃ D:R,D≠0∧∑ i,g i*f i=C D:=by
  classical
  obtain ⟨q,hq⟩:=fraction_list_bezout f h
  choose d hd g hg using fun i=>clear_fraction_poly (R:=R) (q i)
  let D:R:=∏ i,d i
  have hD:D≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hd i)
  let G:ι→R[X]:=fun i=>C (∏ l∈Finset.univ.erase i,d l)*g i
  refine ⟨G,D,hD,?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  change (mapRingHom (algebraMap R K)) (∑ i,G i*f i)=map (algebraMap R K) (C D)
  rw [map_sum,map_C]
  have E(i:ι):map (algebraMap R K) (G i*f i)=C (algebraMap R K D)*(q i*map (algebraMap R K) (f i)):=by
    rw [Polynomial.map_mul]
    dsimp only [G]
    rw [Polynomial.map_mul,map_C,hg]
    have H:(∏ l∈Finset.univ.erase i,d l)*d i=D:=Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [←H,map_mul,C_mul]
    ring
  change (∑ i,map (algebraMap R K) (G i*f i))=C (algebraMap R K D)
  simp_rw [E]
  rw [←Finset.mul_sum,hq,mul_one]
#print axioms clear_fraction_poly
#print axioms fraction_list_bezout
#print axioms coefficient_list_bezout
end D5AtlasRawFractionBezout


