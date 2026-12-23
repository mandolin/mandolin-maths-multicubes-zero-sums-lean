import RR1296D4B2ActualTensorBlockNorm
namespace RR1296D4B2ActualTensorDet
open RR1296D4B2ActualBinaryTensor RR1296D4B2ActualTensorSplit RR1296D4B2ActualTensorBlockNorm
variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
noncomputable def betaLinear (B : I→S) : (I→S) →ₗ[S] (I→S) where
  toFun:=betaAction B
  map_add' x y := by funext i; simp [betaAction];ring
  map_smul' a x := by funext i; simp [betaAction,smul_eq_mul];ring
noncomputable def splitInt : (I→S) ≃ₗ[ℤ] S×(C→S) := (split (S:=S)).restrictScalars ℤ
theorem actual_beta_det_norm (B : I→S) : LinearMap.det ((betaLinear B).restrictScalars ℤ)=Algebra.norm ℤ (B 0) := by
  let e := splitInt (S:=S)
  have H : (e : (I→S)→ₗ[ℤ] S×(C→S)) ∘ₗ ((betaLinear B).restrictScalars ℤ) ∘ₗ (e.symm : S×(C→S)→ₗ[ℤ](I→S)) =
       LinearMap.prodMap (Algebra.lmul ℤ S (B 0)) (LinearMap.id : (C→S)→ₗ[ℤ](C→S)) := by
    apply LinearMap.ext
    intro x
    have F:=betaAction_split B (e.symm x)
    have E : split (e.symm x)=x := e.apply_symm_apply x
    have E0 : e.symm x 0=x.1 := by rfl
    rw [E,E0] at F
    simpa [e,splitInt,betaLinear] using F
  rw [←LinearMap.det_conj _ e,H,LinearMap.det_prodMap,←Algebra.norm_apply]
  simp
#print axioms actual_beta_det_norm
end RR1296D4B2ActualTensorDet



