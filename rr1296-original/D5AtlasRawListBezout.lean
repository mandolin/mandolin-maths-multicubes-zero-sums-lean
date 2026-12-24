import D5AtlasRawLineBezout
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain
namespace D5AtlasRawListBezout
open Polynomial
variable {ι:Type*}[Fintype ι]
/-- A finite actual integral line-polynomial list with no common
    geometric root has a rational Bezout identity. This handles
    the whole five-minor list, not merely a chosen pair. -/
theorem list_rational_bezout (f:ι→ℤ[X])
    (h:∀ t:AlgebraicClosure ℚ,∃ i,eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t (f i)≠0):
    ∃ g:ι→ℚ[X],∑ i,g i*map (Int.castRingHom ℚ) (f i)=1:=by
  classical
  let q:ι→ℚ[X]:=fun i=>map (Int.castRingHom ℚ) (f i)
  let I:Ideal ℚ[X]:=Ideal.span (Set.range q)
  let d:ℚ[X]:=Submodule.IsPrincipal.generator I
  have HI:Ideal.span ({d}:Set ℚ[X])=I:=Ideal.span_singleton_generator I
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
    have HF:f i=0:=(Polynomial.map_eq_zero_iff Int.cast_injective).1 Hq
    exact H (by rw [HF,eval₂_zero])
  have hdeg:d.natDegree=0:=by
    by_contra! E
    let L:=AlgebraicClosure ℚ
    let g:ℚ→+*L:=algebraMap ℚ L
    have hdmap:map g d≠0:=(Polynomial.map_ne_zero_iff g.injective).2 hd
    have hn:(map g d).natDegree≠0:=by rw [natDegree_map_eq_of_injective g.injective];exact E
    have Hdeg:(map g d).degree≠0:=by rw [degree_eq_natDegree hdmap];exact_mod_cast hn
    obtain ⟨t,ht⟩:=IsAlgClosed.exists_root _ Hdeg
    obtain ⟨i,Hi⟩:=h t
    obtain ⟨a,ha⟩:=hdvd i
    have Hq:eval₂ g t (q i)=0:=by rw [ha,eval₂_mul,eval₂_eq_eval_map,ht,zero_mul]
    change eval₂ g t (map (Int.castRingHom ℚ) (f i))=0 at Hq
    rw [eval₂_map] at Hq
    have Eg:g.comp (Int.castRingHom ℚ)=Int.castRingHom L:=by ext z;simp [g]
    exact Hi (by rw [Eg] at Hq;exact Hq)
  have hdunit:IsUnit d:=by
    rw [eq_C_of_natDegree_eq_zero hdeg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro E;apply hd;rw [eq_C_of_natDegree_eq_zero hdeg,E,C_0]))
  have Htop:I=⊤:=HI.symm.trans (Ideal.span_singleton_eq_top.2 hdunit)
  have H1:(1:ℚ[X])∈Ideal.span (Set.range q):=by rw [show Ideal.span (Set.range q)=I from rfl,Htop];trivial
  obtain ⟨g,hg⟩:=Ideal.mem_span_range_iff_exists_fun.mp H1
  exact ⟨g,by simpa [q,smul_eq_mul] using hg⟩

/-- Clear a finite collection of rational Bezout coefficients by one
    positive integer common multiple. -/
theorem list_integer_bezout (f:ι→ℤ[X])
    (h:∀ t:AlgebraicClosure ℚ,∃ i,eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) t (f i)≠0):
    ∃ g:ι→ℤ[X],∃ R:ℤ,0<R∧∑ i,g i*f i=C R:=by
  classical
  obtain ⟨q,hq⟩:=list_rational_bezout f h
  choose d hd g hg using fun i=>D5AtlasRawLineBezout.clear_poly (q i)
  let R:ℤ:=∏ i,d i
  have hR:0<R:=Finset.prod_pos (fun i _=>hd i)
  let G:ι→ℤ[X]:=fun i=>C (∏ l∈Finset.univ.erase i,d l)*g i
  refine ⟨G,R,hR,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  change (mapRingHom (Int.castRingHom ℚ)) (∑ i,G i*f i)=map (Int.castRingHom ℚ) (C R)
  rw [map_sum,map_C]
  have E(i:ι):map (Int.castRingHom ℚ) (G i*f i)=C (R:ℚ)*(q i*map (Int.castRingHom ℚ) (f i)):=by
    rw [Polynomial.map_mul]
    dsimp only [G]
    rw [Polynomial.map_mul,map_C,hg]
    change C ((∏ l∈Finset.univ.erase i,d l:ℤ):ℚ)*(C (d i:ℚ)*q i)*map (Int.castRingHom ℚ) (f i)=_
    have H:(∏ l∈Finset.univ.erase i,d l)*d i=R:=Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [show (R:ℚ)=((∏ l∈Finset.univ.erase i,d l:ℤ):ℚ)*(d i:ℚ) by exact_mod_cast H.symm, C_mul]
    ring
  change (∑ i,map (Int.castRingHom ℚ) (G i*f i))=C (R:ℚ)
  simp_rw [E]
  rw [←Finset.mul_sum]
  rw [hq,mul_one]
#print axioms list_rational_bezout
#print axioms list_integer_bezout
end D5AtlasRawListBezout



