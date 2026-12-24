import RR1296D4B2ActualMatrixReduction
namespace RR1296D4B2ActualIntegerTopUnit
open Module Polynomial Matrix RR1296D4B2ActualModPTopKernel RR1296D4B2ActualModPTopAdjugate RR1296D4B2AdjugateTopCriterion RR1296D4B2ActualMatrixReduction RR1296D4B2ActualOrderReduction RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetIdealEntry
variable {K : Type*} [Field K]
theorem fixed_basis_top_adjugate_modP (f : K[X]) (hf : f.Monic) (hd : f.natDegree=33) (t : K) (ht : f.eval t=0)
    (alpha : AdjoinRoot f) (he : actualEval f t ht alpha=0) (hdiv : alpha∣AdjoinRoot.root f-AdjoinRoot.of f t) :
    ((actualMulMatrix33 f hf hd alpha).adjugate*ᵥactualOneVector33 f hf hd) 32≠0 := by
  obtain ⟨f1,hfactor,hmono,hdeg⟩ := actual_factor_at_root f hf hd t ht
  let b := basis33 f hf hd
  let M := actualMulMatrix33 f hf hd alpha
  let μ := Algebra.lmul K (AdjoinRoot f) alpha
  let ev := actualEval f t ht
  let φ : (Fin 33→K)→ₗ[K]K := ev.toLinearMap.comp b.equivFun.symm.toLinearMap
  have HM (z : Fin 33→K) : b.equivFun.symm (M*ᵥ z)=alpha*b.equivFun.symm z := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    have E := LinearMap.toMatrix_mulVec_repr b b μ (b.equivFun.symm z)
    rw [←Basis.equivFun_apply,LinearEquiv.apply_symm_apply,←Basis.equivFun_apply] at E
    exact E
  change (M.adjugate*ᵥb.equivFun 1) 32≠0
  apply top_adjugate_nonzero_of_eval_kernel M (b.equivFun 1) 32 φ
  · intro z
    change ev (b.equivFun.symm (M*ᵥz))=0
    rw [HM,map_mul,he,zero_mul]
  · change ev (b.equivFun.symm (b.equivFun 1))=1
    rw [LinearEquiv.symm_apply_apply,map_one]
  · intro z hz htop
    have H := HM z
    rw [hz,map_zero] at H
    have E := congrFun (b.equivFun.apply_symm_apply z) 32
    rw [Basis.equivFun_apply,basis33_repr_coeff] at E
    change (actualRepresentative f hf (b.equivFun.symm z)).coeff 32=z 32 at E
    have Hx := actual_kernel_top_coeff f f1 hf hd hdeg t hfactor alpha (b.equivFun.symm z) hdiv H.symm (E.trans htop)
    exact (b.equivFun.apply_symm_apply z).symm.trans (by rw [Hx,map_zero])
noncomputable def actualTopH (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (a : AdjoinRoot f) : ℤ :=
  ((actualMulMatrix33 f hf hd a).adjugate *ᵥ actualOneVector33 f hf hd) 32
theorem actual_integer_topH_nonzero_modp (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (n p : ℕ) [Fact p.Prime]
    (t : ℤ) (hpn : p∣n) (hroot : (n:ℤ)∣f.eval t) (a : AdjoinRoot f)
    (hsum : Ideal.span ({a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t) :
    (actualTopH f hf hd a:ZMod p)≠0 := by
  let F := reducedPoly f p
  let hF := reducedPoly_monic f p hf
  let dF := reducedPoly_degree f p hf hd
  let α := reduceOrder f p a
  let tF := (t:ZMod p)
  have htF : F.eval tF=0 := reducedPoly_root_from_modulus f n p t hpn hroot
  obtain ⟨he,hdiv⟩ := actual_reduced_alpha_conditions f n p t hpn hroot a hsum
  have H := fixed_basis_top_adjugate_modP F hF dF tF htF α he hdiv
  have E : ((actualTopH f hf hd a):ZMod p)=((actualMulMatrix33 F hF dF α).adjugate*ᵥactualOneVector33 F hF dF) 32 := by
    unfold actualTopH
    rw [show (((actualMulMatrix33 f hf hd a).adjugate*ᵥactualOneVector33 f hf hd) 32:ZMod p)=
      (Int.castRingHom (ZMod p)) (((actualMulMatrix33 f hf hd a).adjugate*ᵥactualOneVector33 f hf hd) 32) by rfl]
    rw [RingHom.map_mulVec]
    change ((Int.castRingHom (ZMod p)).mapMatrix (actualMulMatrix33 f hf hd a).adjugate *ᵥ ((Int.castRingHom (ZMod p)) ∘ actualOneVector33 f hf hd)) 32 = _
    rw [RingHom.map_adjugate,matrix33_reduction]
    have Evec : ((Int.castRingHom (ZMod p)) ∘ actualOneVector33 f hf hd)=actualOneVector33 F hF dF := by funext i; exact oneVector33_reduction f p hf hd i
    rw [Evec]
  rw [E]
  exact H
theorem actual_integer_topH_coprime (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (n : ℕ)
    (t : ℤ) (hroot : (n:ℤ)∣f.eval t) (a : AdjoinRoot f)
    (hsum : Ideal.span ({a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t) :
    IsCoprime (n:ℤ) (actualTopH f hf hd a) := by
  apply coprime_of_all_prime_cast_nonzero
  intro p hp hpn
  letI : Fact p.Prime := ⟨hp⟩
  exact actual_integer_topH_nonzero_modp f hf hd n p t hpn hroot a hsum
#print axioms actual_integer_topH_nonzero_modp
#print axioms actual_integer_topH_coprime
end RR1296D4B2ActualIntegerTopUnit

