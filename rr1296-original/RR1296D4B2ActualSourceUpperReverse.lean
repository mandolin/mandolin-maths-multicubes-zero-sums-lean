import RR1296D4B2ExactTargetTranslations
import D6ActualUpper
namespace RR1296D4B2ActualSourceUpperReverse
open Module Polynomial Matrix RR1296D4B2ActualMatrixReduction RR1296D4B2ActualTopRowExact RR1296D4B2ActualIntegerTopUnit GammaActualQuotientMul GammaActualUpperSlots GammaActualUpperFinalChain GammaUpperProductionCore
variable (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33)
theorem matQ_actual_norm (a : AdjoinRoot f) : (matQ f hf a).det=Algebra.norm ℤ a := by
  letI := hf.free_adjoinRoot
  letI := hf.finite_adjoinRoot
  rw [Algebra.norm_apply,←LinearMap.det_toMatrix (AdjoinRoot.powerBasisAux' hf)]
  rfl
include hf hd in theorem actual_slotDet_reverse (D Ef v0 e0 : ℤ[X]) (hD : D.Monic) (hD9 : D.natDegree=9) (hv0 : v0.natDegree<33)
    (q n : ℤ) (hq : q≠0) (hEf : f%ₘ D=C q*Ef) (he0 : v0%ₘ D=C q*e0)
    (hN : Algebra.norm ℤ (AdjoinRoot.mk f v0)=n*q^9) : slotDet D f Ef v0 e0=n := by
  have H := every_actual_slot_det D f Ef v0 e0 hD hD9 hf hd hv0 q hEf he0
  rw [matQ_actual_norm,hN] at H
  change n*q^9=q^9*slotDet D f Ef v0 e0 at H
  exact mul_left_cancel₀ (pow_ne_zero 9 hq) (by simpa [mul_comm] using H.symm)
theorem actualMatrix33_is_reindexed_matQ (a : AdjoinRoot f) :
    actualMulMatrix33 f hf hd a=Matrix.reindex (finCongr hd) (finCongr hd) (matQ f hf a) := by
  ext i j
  simp only [actualMulMatrix33,LinearMap.toMatrix_apply,basis33,Basis.repr_reindex_apply,Basis.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_apply]
  change _=LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf) (lm f a) ((finCongr hd).symm i) ((finCongr hd).symm j)
  rw [LinearMap.toMatrix_apply]
  rfl
noncomputable def sourceTopPhi : Fin f.natDegree→ℤ := Pi.single (⟨32,by omega⟩:Fin f.natDegree) 1
theorem actual_row_is_source_obs (a x : AdjoinRoot f) : actualThetaInt f hf hd a x=obs f hf a (sourceTopPhi f hd) x := by
  let e := finCongr hd
  let j : Fin f.natDegree := ⟨32,by omega⟩
  let b := AdjoinRoot.powerBasisAux' hf
  let M := matQ f hf a
  have Ej : e.symm 32=j := by rfl
  have Ev : (basis33 f hf hd).equivFun x=fun i=>b.repr x (e.symm i) := by
    funext i; rw [Basis.equivFun_apply,basis33,Basis.repr_reindex_apply]
  change ((actualMulMatrix33 f hf hd a).adjugate*ᵥ(basis33 f hf hd).equivFun x) 32= _
  rw [actualMatrix33_is_reindexed_matQ,Matrix.adjugate_reindex,Ev]
  unfold obs alphaMatrix sourceTopPhi
  rw [←dotProduct_mulVec]
  change ((reindex e e M.adjugate)*ᵥ(fun i=>b.repr x (e.symm i))) 32 = (Pi.single j 1) ⬝ᵥ (M.adjugate*ᵥ b.repr x)
  simp only [mulVec,dotProduct,Matrix.reindex_apply,Matrix.submatrix_apply,Ej]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same,one_mul]
    exact e.symm.sum_comp (fun i=>M.adjugate j i * b.repr x i)
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · simp
#print axioms actual_slotDet_reverse
#print axioms actual_row_is_source_obs
end RR1296D4B2ActualSourceUpperReverse

