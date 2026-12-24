import RR1296D3ActualChartGlobalTwist
import RR1296D3ActualLocalFinrank
namespace RR1296D3ActualMatchingLocalLinear
open Multicubes RR1296D2 RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine
open RR1296D3ActualOverlap RR1296D3ActualOverlapEquiv RR1296D3ActualGluedSectionUnique
open RR1296D3ActualAffinePoleSpace RR1296D3AllLabelLocalSix RR1296D3ActualLocalFinrank RR1296D3ActiveCurvePoints
open RR1296D3ActualChartGlobalTwist AlgebraicGeometry CategoryTheory RR1296D3TwoChartUniversal RR1296D3ActualOverlapPoleIff RR1296D3ActualMonomialBasis
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
noncomputable def finiteOverlapAlg : ActualAffine K →ₐ[K] InfinityOverlap K where
  toRingHom := AtoB
  commutes' c := finiteMap_const _ _ _ _
noncomputable def matchingLinear (n : Nat) : (ActualAffine K × InfinityAffine K) →ₗ[K] InfinityOverlap K where
  toFun pq := it^n*finiteOverlapAlg pq.1-algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2
  map_add' pq pr := by
    change it^n*finiteOverlapAlg (pq.1+pr.1)-algebraMap (InfinityAffine K) (InfinityOverlap K) (pq.2+pr.2)=_
    simp only [map_add]
    ring
  map_smul' c pq := by
    change it^n*finiteOverlapAlg (c • pq.1)-algebraMap (InfinityAffine K) (InfinityOverlap K) (c • pq.2)=c • _
    simp only [Algebra.smul_def,map_mul,AlgHom.commutes,←IsScalarTower.algebraMap_apply]
    ring
noncomputable def matchingSubmodule (n : Nat) : Submodule K (ActualAffine K × InfinityAffine K) :=
  (matchingLinear n).ker
theorem mem_matching_iff (n : Nat) (pq : ActualAffine K × InfinityAffine K) :
    pq ∈ matchingSubmodule n ↔ it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) pq.1)=
      algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2 := by
  change (it^n*finiteOverlapAlg pq.1-algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2=0) ↔ _
  rw [sub_eq_zero]
  unfold overlapForward
  rw [IsLocalization.Away.lift_eq]
  rfl
noncomputable def firstLinear : (ActualAffine K × InfinityAffine K) →ₗ[K] ActualAffine K :=
 LinearMap.fst K _ _
noncomputable def localMatchingSubmodule (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
 Submodule K (ActualAffine K × InfinityAffine K) :=
 matchingSubmodule (rrN b) ⊓ (localSubmodule u i x y b).comap firstLinear
theorem mem_localMatching_iff (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (pq : ActualAffine K × InfinityAffine K) :
    pq ∈ localMatchingSubmodule u i x y b ↔
      (it^(rrN b)*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) pq.1)=
      algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2) ∧
      localCondition u i x y b hu pq.1 := by
  change (pq ∈ matchingSubmodule (rrN b) ∧ pq.1 ∈ localSubmodule u i x y b) ↔ _
  rw [mem_matching_iff,mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1]
  constructor
  · tauto
  · rintro ⟨h,hl⟩
    exact ⟨h,(poleBound_iff_actual_overlap (rrN b) (actual_rrN_bound b) _).mpr ⟨pq.2,h⟩,hl⟩
noncomputable def firstLocal (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
 localMatchingSubmodule u i x y b →ₗ[K] localSubmodule u i x y b where
  toFun pq := ⟨pq.val.1,pq.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem firstLocal_injective (u i : K) (x y : Fin 4 → K) (b : RRLabel) :
 Function.Injective (firstLocal u i x y b) := by
  intro a c h
  have H : a.val.1=c.val.1 := congrArg Subtype.val h
  apply Subtype.ext
  apply Prod.ext H
  apply infinity_overlap_injective
  have ha := (mem_matching_iff _ _).mp a.property.1
  have hc := (mem_matching_iff _ _).mp c.property.1
  rw [H] at ha
  exact ha.symm.trans hc
theorem firstLocal_surjective (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
 Function.Surjective (firstLocal u i x y b) := by
  intro p
  have hp := ((mem_localSubmodule_iff u i x y b hu hi hg hx0 hx1 _).mp p.property).1
  obtain ⟨q,hq⟩ := (poleBound_iff_actual_overlap (rrN b) (actual_rrN_bound b) _).mp hp
  exact ⟨⟨(p.val,q),⟨(mem_matching_iff _ _).mpr hq,p.property⟩⟩,Subtype.ext rfl⟩
noncomputable def localMatchingEquiv (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0) :
 localMatchingSubmodule u i x y b ≃ₗ[K] localSubmodule u i x y b :=
 LinearEquiv.ofBijective (firstLocal u i x y b) ⟨firstLocal_injective _ _ _ _ _,firstLocal_surjective _ _ _ _ _ hu hi hg hx0 hx1⟩
theorem localMatching_finrank_six (u i : K) (x y : Fin 4 → K) (b : RRLabel)
    (hu : u^3=2) (hi : i^2= -1) (hg : goodParams x y) (hx0 : x 0≠0) (hx1 : x 1≠0)
    (hdet : (rrLeadingBlock b (rrChartMatrix u i x y b)).det≠0) :
 Module.finrank K (localMatchingSubmodule u i x y b)=6 := by
  rw [LinearEquiv.finrank_eq (localMatchingEquiv u i x y b hu hi hg hx0 hx1),
    actual_local_finrank_six u i x y b hdet]
#print axioms localMatchingEquiv
#print axioms localMatching_finrank_six
end RR1296D3ActualMatchingLocalLinear

