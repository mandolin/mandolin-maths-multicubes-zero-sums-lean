import RR1296D3RealSchemeGlue
namespace RR1296D3ActualChartGlobalTwist
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualOverlap
open RR1296D3RealSchemeGlue RR1296D3TwoChartUniversal RR1296D3ActualOverlapEquiv
open RR1296D3ActualGluedSectionUnique
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable (K : Type u) [Field K] [CharZero K]
noncomputable def overlapScheme : Scheme.{u} := Spec (CommRingCat.of (InfinityOverlap K))
noncomputable def overlapFiniteLeg : overlapScheme K ⟶ finiteScheme K :=
  Spec.map (CommRingCat.ofHom (AtoB (K:=K)))
noncomputable def overlapInfinityLeg : overlapScheme K ⟶ infinityScheme K :=
  Spec.map (CommRingCat.ofHom (algebraMap (InfinityAffine K) (InfinityOverlap K)))
noncomputable def finiteGlobalEquiv : Γ(finiteScheme K, ⊤) ≃+* ActualAffine K :=
  (Scheme.ΓSpecIso (CommRingCat.of (ActualAffine K))).commRingCatIsoToRingEquiv
noncomputable def infinityGlobalEquiv : Γ(infinityScheme K, ⊤) ≃+* InfinityAffine K :=
  (Scheme.ΓSpecIso (CommRingCat.of (InfinityAffine K))).commRingCatIsoToRingEquiv
noncomputable def overlapGlobalEquiv : Γ(overlapScheme K, ⊤) ≃+* InfinityOverlap K :=
  (Scheme.ΓSpecIso (CommRingCat.of (InfinityOverlap K))).commRingCatIsoToRingEquiv
theorem finite_restriction (p : Γ(finiteScheme K, ⊤)) :
    overlapGlobalEquiv K ((overlapFiniteLeg K).appTop p) =
      AtoB (finiteGlobalEquiv K p) := by
  exact congrArg (fun f : Γ(finiteScheme K, ⊤) ⟶ CommRingCat.of (InfinityOverlap K) => f p)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (AtoB (K:=K))))
theorem infinity_restriction (q : Γ(infinityScheme K, ⊤)) :
    overlapGlobalEquiv K ((overlapInfinityLeg K).appTop q) =
      algebraMap (InfinityAffine K) (InfinityOverlap K) (infinityGlobalEquiv K q) := by
  exact congrArg (fun f : Γ(infinityScheme K, ⊤) ⟶ CommRingCat.of (InfinityOverlap K) => f q)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap (InfinityAffine K) (InfinityOverlap K))))
noncomputable def twistUnit (n:Nat) : (InfinityOverlap K)ˣ where
  val := it^n
  inv := is^n
  val_inv := by rw [←mul_pow,it_is,one_pow]
  inv_val := by rw [mul_comm,←mul_pow,it_is,one_pow]
noncomputable def actualGlobalTwistUnit (n:Nat) : Γ(overlapScheme K, ⊤)ˣ :=
  Units.map (overlapGlobalEquiv K).symm.toMonoidHom (twistUnit K n)
def actualGlobalMatching (n:Nat) (pq : Γ(finiteScheme K, ⊤) × Γ(infinityScheme K, ⊤)) : Prop :=
  (actualGlobalTwistUnit K n : Γ(overlapScheme K, ⊤)) * (overlapFiniteLeg K).appTop pq.1 =
  (overlapInfinityLeg K).appTop pq.2
theorem actualGlobalMatching_iff (n:Nat) (p : Γ(finiteScheme K, ⊤)) (q : Γ(infinityScheme K, ⊤)) :
  actualGlobalMatching K n (p,q) ↔ it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) (finiteGlobalEquiv K p))=
    algebraMap (InfinityAffine K) (InfinityOverlap K) (infinityGlobalEquiv K q) := by
  unfold actualGlobalMatching
  rw [←(overlapGlobalEquiv K).injective.eq_iff,map_mul,finite_restriction,infinity_restriction]
  have h : overlapGlobalEquiv K (actualGlobalTwistUnit K n : Γ(overlapScheme K, ⊤))=it^n := by
    change overlapGlobalEquiv K ((overlapGlobalEquiv K).symm (it^n))=it^n
    simp
  rw [h]
  unfold overlapForward
  rw [IsLocalization.Away.lift_eq]
noncomputable def actualGlobalMatchingEquiv (n:Nat) :
 {pq : Γ(finiteScheme K, ⊤) × Γ(infinityScheme K, ⊤) // actualGlobalMatching K n pq} ≃
 {pq : ActualAffine K × InfinityAffine K // it^n*overlapForward (algebraMap (ActualAffine K) (FiniteOverlap K) pq.1)=
    algebraMap (InfinityAffine K) (InfinityOverlap K) pq.2} where
  toFun pq := ⟨(finiteGlobalEquiv K pq.val.1,infinityGlobalEquiv K pq.val.2), (actualGlobalMatching_iff K n _ _).mp pq.property⟩
  invFun pq := ⟨((finiteGlobalEquiv K).symm pq.val.1,(infinityGlobalEquiv K).symm pq.val.2), by
    apply (actualGlobalMatching_iff K n _ _).mpr
    simpa only [RingEquiv.apply_symm_apply] using pq.property⟩
  left_inv pq := by apply Subtype.ext; exact Prod.ext (RingEquiv.symm_apply_apply _ _) (RingEquiv.symm_apply_apply _ _)
  right_inv pq := by apply Subtype.ext; exact Prod.ext (RingEquiv.apply_symm_apply _ _) (RingEquiv.apply_symm_apply _ _)
noncomputable def actualGlobalMatchingPoleEquiv [IsAlgClosed K] (n : Nat) (hn : 4≤n) :
 {p : ActualAffine K // RR1296D3ActualAffinePoleSpace.poleBound n p} ≃
 {pq : Γ(finiteScheme K, ⊤) × Γ(infinityScheme K, ⊤) // actualGlobalMatching K n pq} :=
 (gluedSectionsEquiv n hn).trans (actualGlobalMatchingEquiv K n).symm
#print axioms twistUnit
#print axioms finite_restriction
#print axioms infinity_restriction
#print axioms actualGlobalMatchingPoleEquiv
end RR1296D3ActualChartGlobalTwist
