import RR1296D3ActualMonomialBasis
import Mathlib.RingTheory.AdjoinRoot
namespace RR1296D3ActualAffineNormalForm
open D3Isolated Polynomial Module
open scoped BigOperators
variable {K : Type*} [Field K]
noncomputable def actualCurvePoly : Polynomial (Polynomial K) :=
  X^3-C (rrBottom (K:=K))
abbrev ActualAffine (K : Type*) [Field K] := AdjoinRoot (actualCurvePoly (K:=K))
theorem curvePoly_monic : (actualCurvePoly (K:=K)).Monic := by
  exact monic_X_pow_sub_C _ (by decide)
theorem curvePoly_degree : (actualCurvePoly (K:=K)).natDegree=3 := by
  exact natDegree_X_pow_sub_C
noncomputable def normalBasis : Basis (Fin 3) (Polynomial K) (ActualAffine K) :=
  (AdjoinRoot.powerBasis' (curvePoly_monic (K:=K))).basis.reindex (finCongr (curvePoly_degree (K:=K)))
theorem normalBasis_apply (j : Fin 3) :
    normalBasis (K:=K) j=(AdjoinRoot.root (actualCurvePoly (K:=K)))^j.val := by
  unfold normalBasis
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl
noncomputable def normalEquiv : ActualAffine K ≃ₗ[Polynomial K] (Fin 3 → Polynomial K) :=
  (normalBasis (K:=K)).equivFun
theorem normalEquiv_symm (p : Fin 3 → Polynomial K) :
    (normalEquiv (K:=K)).symm p =
      ∑ j : Fin 3, algebraMap (Polynomial K) (ActualAffine K) (p j) *
        (AdjoinRoot.root (actualCurvePoly (K:=K)))^j.val := by
  unfold normalEquiv
  rw [Basis.equivFun_symm_apply]
  simp only [normalBasis_apply,Algebra.smul_def]
theorem actual_affine_unique_normal_form (p : ActualAffine K) :
    ∃! a : Fin 3 → Polynomial K,
      p = ∑ j : Fin 3, algebraMap (Polynomial K) (ActualAffine K) (a j) *
        (AdjoinRoot.root (actualCurvePoly (K:=K)))^j.val := by
  refine ⟨normalEquiv p,?_,?_⟩
  · dsimp only
    rw [← normalEquiv_symm,LinearEquiv.symm_apply_apply]
  · intro a ha
    apply (normalEquiv (K:=K)).symm.injective
    rw [LinearEquiv.symm_apply_apply,normalEquiv_symm]
    exact ha.symm
theorem actual_affine_root_relation :
    (AdjoinRoot.root (actualCurvePoly (K:=K)))^3 =
      algebraMap (Polynomial K) (ActualAffine K) (rrBottom (K:=K)) := by
  have H := AdjoinRoot.mk_self (f:=actualCurvePoly (K:=K))
  change AdjoinRoot.mk (actualCurvePoly (K:=K)) (X^3-C (rrBottom (K:=K)))=0 at H
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at H
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.mp H
#print axioms actual_affine_unique_normal_form
#print axioms actual_affine_root_relation
end RR1296D3ActualAffineNormalForm