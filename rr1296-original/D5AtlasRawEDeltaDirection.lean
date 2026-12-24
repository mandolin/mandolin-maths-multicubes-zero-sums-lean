import D5AtlasRawPhysicalAffine
namespace D5AtlasRawEDeltaDirection
open QuadraticAlgebra D5PhasePolynomial D5SixNormBridge D5PhaseBaseChange
open D5AtlasRawDeltaSplit D5AtlasRawPhysicalTorus D5AtlasRawSplitDim D5AtlasRawBoundaryFull
open D5AtlasRawDegree D5AtlasRawDegreeEval D5AtlasRawDegreeExtension D5AtlasRawDeltaLineEval
open D5AtlasRawFiniteNoRootPremise D5AtlasRawSplitRoots D5AtlasRawGenericDirection
open D5AtlasRawPairDirection D5AtlasRawPhysicalAffine D5AtlasRawPhysicalConstantReal D5AtlasRawDeltaDet
/-- Actual (e,Delta) pair direction, including the split boundary
    and both nonzero torus branches. -/
theorem physical_e_delta_direction (d A:ℚ)(w:Tri A)(eta:Q A)(hd:d≠0)(hA:A≠0)
    (he:QuadraticAlgebra.norm eta≠0)(hw:QuadraticAlgebra.norm (triNorm d A w)≠0)
    (a:Fin 6→ℚ)(ha:MvPolynomial.eval a (eP d A w eta)≠0∨MvPolynomial.eval a (deltaP d A w eta)≠0):
    ∃ D:R,D≠0∧∀ h:Fin 6→ℚ,MvPolynomial.eval h D≠0→
      ∀ t:AlgebraicClosure ℚ,
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun i=>algebraMap ℚ _ (a i)+t*algebraMap ℚ _ (h i)) (eP d A w eta)≠0∨
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun i=>algebraMap ℚ _ (a i)+t*algebraMap ℚ _ (h i)) (deltaP d A w eta)≠0:=by
  let g:Fin 2→R:=![eP d A w eta,deltaP d A w eta]
  have Hbase:∃ i,MvPolynomial.eval a (g i)≠0:=by
    rcases ha with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  have Hbad(x:Fin 6→O)(hx:∀ i,MvPolynomial.eval₂ (algebraMap ℚ O) x (g i)=0):
      ∃ L:IntermediateField ℚ O,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
    let φ:ℚ→+*O:=algebraMap ℚ O
    let wO:=Tmap φ A w
    let etaO:=Qmap φ A eta
    obtain ⟨j,r,s,t,hj,hj0,hr,hs,ht,hS,hP,h1,h2,h3⟩:=split_roots (φ d) (φ A) (fun E=>hd (φ.injective (by simpa using E))) (fun E=>hA (φ.injective (by simpa using E))) (by norm_num)
    have heO:QuadraticAlgebra.norm etaO≠0:=by rw [D5AtlasRawFiniteNoRootPremise.norm_map];exact fun E=>he (φ.injective (by simpa using E))
    have hwO:QuadraticAlgebra.norm (triNorm (φ d) (φ A) wO)≠0:=by rw [←Tmap_norm,D5AtlasRawFiniteNoRootPremise.norm_map];exact fun E=>hw (φ.injective (by simpa using E))
    have hcj:IsAlgebraic ℚ j:=root_constant (-A) j 2 (by decide) (by rw [hj,map_neg])
    have hcr:IsAlgebraic ℚ r:=root_constant d r 3 (by decide) hr
    have hcs:IsAlgebraic ℚ s:=root_constant d s 3 (by decide) hs
    have hct:IsAlgebraic ℚ t:=root_constant d t 3 (by decide) ht
    have hk:=fixed_scaling (φ d) (φ A) j r s t hS hP hr hj wO etaO heO hwO
    have hj':(-j)^2= -(φ A):=by rw [neg_sq,hj]
    have hl:=fixed_scaling (φ d) (φ A) (-j) r s t hS hP hr hj' wO etaO heO hwO
    simp only [D5AtlasRawPhysicalCover.fixedPlus,neg_neg] at hl
    have hkC:=fixed_isAlg A w eta j r s t hcj hcr hcs hct
    have hlC:=fixed_isAlg A w eta (-j) r s t hcj.neg hcr hcs hct
    simp only [D5AtlasRawPhysicalCover.fixedPlus,neg_neg] at hlC
    have H_e:=hx 0
    change MvPolynomial.eval₂ φ x (eP d A w eta)=0 at H_e
    rw [MvPolynomial.eval₂_eq_eval_map,map_e,actual_e] at H_e
    have hD:=hx 1
    change MvPolynomial.eval₂ φ x (deltaP d A w eta)=0 at hD
    rw [MvPolynomial.eval₂_eq_eval_map,map_delta,actual_delta] at hD
    by_cases hm:QuadraticAlgebra.norm (lambdaPoly (φ d) (φ A) etaO x)=0
    · exact physical_boundary (φ d) (φ A) j r s t hS hP hr hs ht hj hj0 h1 h2 h3
        (isAlgebraic_algebraMap A) hcj hcr hcs hct wO etaO x heO hk hl hkC hlC hm hD
    · have H:(wPoly (φ d) (φ A) wO etaO x 2).im*(wPoly (φ d) (φ A) wO etaO x 1).re=0:=by
        unfold cross at hD
        rw [H_e,zero_mul,zero_sub,neg_eq_zero] at hD
        rw [mul_comm]
        exact hD
      rcases mul_eq_zero.mp H with Hs|Ha
      · exact physical_affine (φ d) (φ A) j r s t hS hP hr hs ht hj hj0 h1 h2 h3
          (isAlgebraic_algebraMap A) hcj hcr hcs hct wO etaO x hk hl hkC hlC hm H_e Hs
      · exact physical_constant_real (φ d) (φ A) j r s t hS hP hr hs ht hj hj0 h1 h2 h3
          (isAlgebraic_algebraMap A) hcj hcr hcs hct wO etaO x hk hkC hlC hm H_e Ha
  obtain ⟨D,hD,H⟩:=direction_for_list a g Hbase Hbad
  refine ⟨D,hD,?_⟩
  intro h hh t
  obtain ⟨i,Hi⟩:=H h hh t
  fin_cases i
  · exact Or.inl Hi
  · exact Or.inr Hi
#print axioms physical_e_delta_direction
end D5AtlasRawEDeltaDirection
