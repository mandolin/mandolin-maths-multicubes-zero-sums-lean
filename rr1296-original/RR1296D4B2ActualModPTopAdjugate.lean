import RR1296D4B2ActualModPTopKernel
namespace RR1296D4B2ActualModPTopAdjugate
open Module Polynomial Matrix RR1296D4B2ActualModPTopKernel RR1296D4B2AdjugateTopCriterion
variable {K : Type*} [Field K]
noncomputable def actualEval (f : K[X]) (t : K) (ht : f.eval t=0) : AdjoinRoot f→ₐ[K]K :=
  AdjoinRoot.liftAlgHom f (AlgHom.id K K) t (by simpa [eval₂_id] using ht)
noncomputable def actualMulMatrix (f : K[X]) (hf : f.Monic) (a : AdjoinRoot f) : Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
  LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hf) (AdjoinRoot.powerBasisAux' hf) (Algebra.lmul K (AdjoinRoot f) a)
theorem actual_top_adjugate_modP (f : K[X]) (hf : f.Monic) (hd : f.natDegree=33) (t : K) (ht : f.eval t=0)
    (alpha : AdjoinRoot f) (he : actualEval f t ht alpha=0)
    (hdiv : alpha∣AdjoinRoot.root f-AdjoinRoot.of f t) :
    ((actualMulMatrix f hf alpha).adjugate *ᵥ (AdjoinRoot.powerBasisAux' hf).equivFun 1) ⟨32,by omega⟩≠0 := by
  obtain ⟨f1,hfactor,hmono,hdeg⟩ := actual_factor_at_root f hf hd t ht
  let b := AdjoinRoot.powerBasisAux' hf
  let M := actualMulMatrix f hf alpha
  let μ := Algebra.lmul K (AdjoinRoot f) alpha
  let ev := actualEval f t ht
  let φ : (Fin f.natDegree→K)→ₗ[K]K := ev.toLinearMap.comp b.equivFun.symm.toLinearMap
  let j : Fin f.natDegree := ⟨32,by omega⟩
  have HM (z : Fin f.natDegree→K) : b.equivFun.symm (M*ᵥ z)=alpha*b.equivFun.symm z := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have E := LinearMap.toMatrix_mulVec_repr b b μ (b.equivFun.symm z)
    rw [←Basis.equivFun_apply,LinearEquiv.apply_symm_apply,←Basis.equivFun_apply] at E
    exact E
  change (M.adjugate*ᵥb.equivFun 1) j≠0
  apply top_adjugate_nonzero_of_eval_kernel M (b.equivFun 1) j φ
  · intro z
    change ev (b.equivFun.symm (M*ᵥz))=0
    rw [HM,map_mul,he,zero_mul]
  · change ev (b.equivFun.symm (b.equivFun 1))=1
    rw [LinearEquiv.symm_apply_apply,map_one]
  · intro z hz htop
    have H := HM z
    rw [hz,map_zero] at H
    have E := congrFun (b.equivFun.apply_symm_apply z) j
    rw [Basis.equivFun_apply] at E
    change (actualRepresentative f hf (b.equivFun.symm z)).coeff 32=z j at E
    have Hx := actual_kernel_top_coeff f f1 hf hd hdeg t hfactor alpha (b.equivFun.symm z) hdiv H.symm (E.trans htop)
    exact (b.equivFun.apply_symm_apply z).symm.trans (by rw [Hx,map_zero])
#print axioms actual_top_adjugate_modP
end RR1296D4B2ActualModPTopAdjugate


