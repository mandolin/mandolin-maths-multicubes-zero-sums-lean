import RR1296D3ActualOverlapPoleIff
namespace RR1296D3ActualGluedSectionUnique
open Polynomial RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3TwoChartUniversal RR1296D3ActualOverlap RR1296D3ActualOverlapPoleIff
open RR1296D3ActualAffinePoleSpace RR1296D3ActualOverlapRegular
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
theorem X_regular_in_monic_adjoin (f : Polynomial (Polynomial K)) (hf : f.Monic) :
    algebraMap (Polynomial K) (AdjoinRoot f) Polynomial.X ∈ nonZeroDivisors (AdjoinRoot f) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  let E := (AdjoinRoot.powerBasis' hf).basis.equivFun
  apply E.injective
  rw [map_zero]
  have H := congrArg E hx
  rw [←Algebra.smul_def,map_smul,map_zero] at H
  funext j
  have Hj := congrFun H j
  change Polynomial.X * E x j=0 at Hj
  exact (mul_eq_zero.mp Hj).resolve_left Polynomial.X_ne_zero
theorem infinity_t_regular : (infinity_t (K:=K)) ∈ nonZeroDivisors (InfinityAffine K) :=
  X_regular_in_monic_adjoin _ (monic_X_pow_sub_C _ (by decide))
theorem finite_s_regular : (finite_s (K:=K)) ∈ nonZeroDivisors (ActualAffine K) :=
  X_regular_in_monic_adjoin _ (curvePoly_monic (K:=K))
theorem infinity_overlap_injective :
    Function.Injective (algebraMap (InfinityAffine K) (InfinityOverlap K)) := by
  apply IsLocalization.injective (M:=Submonoid.powers (infinity_t (K:=K)))
  intro x hx
  obtain ⟨n,rfl⟩ := hx
  exact pow_mem infinity_t_regular _
theorem finite_overlap_injective :
    Function.Injective (algebraMap (ActualAffine K) (FiniteOverlap K)) := by
  apply IsLocalization.injective (M:=Submonoid.powers (finite_s (K:=K)))
  intro x hx
  obtain ⟨n,rfl⟩ := hx
  exact pow_mem finite_s_regular _
theorem poleBound_iff_unique_glued (n : Nat) (hn : 4 ≤ n) (p : ActualAffine K) :
    poleBound n p ↔ ∃! q : InfinityAffine K,
      it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) p) =
      algebraMap (InfinityAffine K) (InfinityOverlap K) q := by
  rw [poleBound_iff_actual_overlap n hn]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,hq,?_⟩
    intro q' hq'
    apply infinity_overlap_injective
    exact hq'.symm.trans hq
  · rintro ⟨q,hq,_⟩
    exact ⟨q,hq⟩
noncomputable def gluedSectionsEquiv (n : Nat) (hn : 4 ≤ n) :
    {p : ActualAffine K // poleBound n p} ≃
      {pq : ActualAffine K × InfinityAffine K //
        it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) pq.1)=
          algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2} where
  toFun p := ⟨(p.val,normalizedInfinityAffine n (normalEquiv p.val)),by
    have H := normalized_overlap_equality n hn (normalEquiv p.val) ((poleBound_iff n hn p.val).mp p.property)
    rwa [LinearEquiv.symm_apply_apply] at H⟩
  invFun pq := ⟨pq.val.1,(poleBound_iff_actual_overlap n hn _).mpr ⟨pq.val.2,pq.property⟩⟩
  left_inv p := rfl
  right_inv pq := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply infinity_overlap_injective
      have hp := (poleBound_iff_actual_overlap n hn pq.val.1).mpr ⟨pq.val.2,pq.property⟩
      have H := normalized_overlap_equality n hn (normalEquiv pq.val.1) ((poleBound_iff n hn _).mp hp)
      rw [LinearEquiv.symm_apply_apply] at H
      exact H.symm.trans pq.property
#print axioms finite_overlap_injective
#print axioms infinity_overlap_injective
#print axioms poleBound_iff_unique_glued
#print axioms gluedSectionsEquiv
end RR1296D3ActualGluedSectionUnique
