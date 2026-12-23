import D5HyperplaneCubic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace D5CubicQuadProper
open scoped BigOperators
open D5NoPlaneDimension D5NoLinearFactor D5AffinePolynomial D5HyperplaneCubic
open MvPolynomial
variable {K:Type*} [Field K] [Infinite K] [IsAlgClosed K]

/-- Algebraic Nullstellensatz form of the proper-section step:
    an irreducible cubic's zero locus cannot be contained in the
    zero locus of a nonzero degree-two polynomial. -/
theorem cubic_quad_common_nonzero {σ:Type*} [Fintype σ]
    (f q:MvPolynomial σ K)(hf:Irreducible f)(hdeg:f.totalDegree=3)
    (hq:q.totalDegree≤2)(hq0:q≠0):
    ∃x:σ→K,eval x f=0 ∧ eval x q≠0 := by
  classical
  by_contra! H
  let J:Ideal (MvPolynomial σ K):=Ideal.span {f}
  have hJ:J.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  letI := hJ
  have hm:q∈vanishingIdeal K (zeroLocus K J) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    have hf0:eval x f=0 := by
      have E:= (mem_zeroLocus_iff.mp hx) f (Ideal.mem_span_singleton_self f)
      simpa [aeval_eq_eval] using E
    simpa [aeval_eq_eval] using H x hf0
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=K) J] at hm
  exact (degree3_not_divides_degree2 f q hdeg hq hq0) (Ideal.mem_span_singleton.mp hm)

noncomputable def chartQ (I:V4 K→ₗ[K]V K)(P:V K):MvPolynomial (Fin 4) K :=
  ∑i,MvPolynomial.C (P i)*(linPoly ((LinearMap.proj i).comp I))^2

theorem eval_chartQ (I:V4 K→ₗ[K]V K)(P:V K)(x:V4 K):
    eval x (chartQ I P)=quad P (I x) := by
  simp [chartQ,eval_linPoly,quad,T,pow_two,mul_assoc]

theorem chartQ_degree (I:V4 K→ₗ[K]V K)(P:V K):(chartQ I P).totalDegree≤2 := by
  apply IsHomogeneous.totalDegree_le
  unfold chartQ
  apply IsHomogeneous.sum
  intro i hi
  simpa using ((linPoly_homogeneous ((LinearMap.proj i).comp I)).pow 2).C_mul (P i)

theorem exists_chart_hyperplane (L:V K→ₗ[K]K)(v:V K)(hv:L v=1):
    ∃I:V4 K→ₗ[K]V K,Function.Injective I ∧ LinearMap.range I=LinearMap.ker L := by
  classical
  have hs:Function.Surjective L := fun a=>⟨a•v,by simp [hv]⟩
  have hr:LinearMap.range L=⊤ := LinearMap.range_eq_top.mpr hs
  have hd:=LinearMap.finrank_range_add_finrank_ker L
  rw [hr,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have h4:Module.finrank K (LinearMap.ker L)=4:=by omega
  let E : V4 K≃ₗ[K]LinearMap.ker L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,h4])
  let I:V4 K→ₗ[K]V K:=(LinearMap.ker L).subtype.comp E.toLinearMap
  refine ⟨I,(LinearMap.ker L).subtype_injective.comp E.injective,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩:=LinearMap.mem_range.mp hx
    exact (E y).property
  · intro hx
    exact LinearMap.mem_range.mpr ⟨E.symm ⟨x,hx⟩,by simp [I]⟩

theorem chartQ_ne_zero (I:V4 K→ₗ[K]V K)(P:V K)(L:V K→ₗ[K]K)(v:V K)
    (hI:LinearMap.range I=LinearMap.ker L)(hv:L v=1)
    (i j k:Fin 5)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
    (hi:P i≠0)(hj:P j≠0)(hk:P k≠0)(h2:(2:K)≠0):
    chartQ I P≠0 := by
  obtain ⟨x,hx,hq⟩:=quad_nonzero_on_ker P i j k hij hik hjk hi hj hk h2 L v hv
  have hxR:x∈LinearMap.range I := by rw [hI]; exact LinearMap.mem_ker.mpr hx
  obtain ⟨y,hy⟩:=LinearMap.mem_range.mp hxR
  intro H
  have E:=eval_chartQ I P y
  rw [H,map_zero,hy] at E
  exact hq E.symm

/-- The original geometric noncontainment needed for the two
    characteristic-zero bad intersections, over an algebraically closed field. -/
theorem cubic_section_quad_proper (P:V K)(L:V K→ₗ[K]K)(v:V K)(hv:L v=1)
    (i j k:Fin 5)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
    (hi:P i≠0)(hj:P j≠0)(hk:P k≠0)(h2:(2:K)≠0)(h6:(6:K)≠0) :
    ∃A:V K,L A=0 ∧ D5NoPlaneDimension.C A=0 ∧ quad P A≠0 := by
  obtain ⟨I,hI,hR⟩:=exists_chart_hyperplane L v hv
  obtain ⟨x,hCx,hQx⟩:=cubic_quad_common_nonzero (chartC I) (chartQ I P)
    (chartC_irreducible I hI h6) (chartC_degree I hI h6) (chartQ_degree I P)
    (chartQ_ne_zero I P L v hR hv i j k hij hik hjk hi hj hk h2)
  refine ⟨I x,?_,?_,?_⟩
  · have H:I x∈LinearMap.range I:=LinearMap.mem_range_self I x
    rw [hR] at H
    exact LinearMap.mem_ker.mp H
  · simpa [eval_chartC] using hCx
  · simpa [eval_chartQ] using hQx

theorem q0_unit_vector (P:V K)(i:Fin 5)(hi:P i≠0) :
    ∃v:V K,diagB P P v=1 := by
  classical
  let e:V K:=Pi.single i 1
  have he:diagB P P e=P i*P i := by
    rw [diagB_apply,T,Finset.sum_eq_single i]
    · simp [e,Pi.single_apply]
    · intro j _ hj
      simp [e,Pi.single_apply,hj]
    · simp
  have hne:diagB P P e≠0 := by rw [he]; exact mul_ne_zero hi hi
  refine ⟨(diagB P P e)⁻¹•e,?_⟩
  simp [hne]

theorem actual_q0_d0_proper (P:V K)
    (i j k:Fin 5)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
    (hi:P i≠0)(hj:P j≠0)(hk:P k≠0)(h2:(2:K)≠0)(h6:(6:K)≠0):
    ∃A:V K,T P P A=0 ∧ D5NoPlaneDimension.C A=0 ∧ T P A A≠0 := by
  obtain ⟨v,hv⟩:=q0_unit_vector P i hi
  obtain ⟨A,hL,hC,hQ⟩:=cubic_section_quad_proper P (diagB P P) v hv i j k hij hik hjk hi hj hk h2 h6
  exact ⟨A,by simpa [diagB_apply] using hL,hC,hQ⟩

theorem actual_a1a2_d0_proper (P:V K)
    (i j k:Fin 5)(hij:i≠j)(hik:i≠k)(hjk:j≠k)
    (hi:P i≠0)(hj:P j≠0)(hk:P k≠0)(h2:(2:K)≠0)(h6:(6:K)≠0):
    ∃A:V K,A 0+A 1=0 ∧ D5NoPlaneDimension.C A=0 ∧ T P A A≠0 := by
  let L:V K→ₗ[K]K := {
    toFun:=fun x=>x 0+x 1
    map_add':=by intro x y; simp only [Pi.add_apply]; ring
    map_smul':=by intro a x; simp [Pi.smul_apply,smul_eq_mul,mul_add] }
  let v:V K:=Pi.single 0 1
  have hv:L v=1 := by simp [L,v,Pi.single_apply]
  obtain ⟨A,hL,hC,hQ⟩:=cubic_section_quad_proper P L v hv i j k hij hik hjk hi hj hk h2 h6
  exact ⟨A,hL,hC,hQ⟩

#print axioms cubic_quad_common_nonzero
#print axioms eval_chartQ
#print axioms chartQ_degree
#print axioms exists_chart_hyperplane
#print axioms chartQ_ne_zero
#print axioms cubic_section_quad_proper
#print axioms actual_q0_d0_proper
#print axioms actual_a1a2_d0_proper
end D5CubicQuadProper
