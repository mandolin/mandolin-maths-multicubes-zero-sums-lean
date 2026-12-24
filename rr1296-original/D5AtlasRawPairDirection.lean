import D5AtlasRawBoundaryFull
import D5AtlasRawGenericDirection
import D5AtlasRawDegreeExtension
import D5AtlasRawDeltaLineEval
import D5AtlasRawFiniteNoRootPremise
namespace D5AtlasRawPairDirection
open QuadraticAlgebra D5PhasePolynomial D5SixNormBridge D5PhaseBaseChange
open D5AtlasRawDeltaSplit D5AtlasRawPhysicalTorus D5AtlasRawSplitDim D5AtlasRawBoundaryFull
open D5AtlasRawDegree D5AtlasRawDegreeEval D5AtlasRawDegreeExtension D5AtlasRawDeltaLineEval
open D5AtlasRawFiniteNoRootPremise D5AtlasRawSplitRoots D5AtlasRawGenericDirection
variable {K L:Type*}[Field K][Field L]
theorem map_delta (f:K→+*L)(d A:K)(w:Tri A)(eta:Q A):
    MvPolynomial.map f (deltaP d A w eta)=deltaP (f d) (f A) (Tmap f A w) (Qmap f A eta):=by
  simp only [deltaP,map_sub,map_mul]
  change (pm f A (wP d A w eta 2)).re*(pm f A (wP d A w eta 1)).im-
    (pm f A (wP d A w eta 1)).re*(pm f A (wP d A w eta 2)).im=_
  rw [congrFun (pm_wp f d A w eta) 1,congrFun (pm_wp f d A w eta) 2]
theorem fixed_isAlg {K:Type}[Field K][CharZero K](A:ℚ)(w:Tri A)(eta:Q A)(j r s t:K)
    (hj:IsAlgebraic ℚ j)(hr:IsAlgebraic ℚ r)(hs:IsAlgebraic ℚ s)(ht:IsAlgebraic ℚ t):
    ∀ i,IsAlgebraic ℚ (qEval (algebraMap ℚ K A) (-j) (Qmap (algebraMap ℚ K) A eta)*
      evalThree (algebraMap ℚ K A) j r s t (Tmap (algebraMap ℚ K) A w) i):=by
  have hC(a:ℚ):IsAlgebraic ℚ (algebraMap ℚ K a):=isAlgebraic_algebraMap a
  have E(j:K)(hj:IsAlgebraic ℚ j)(z:Q A):IsAlgebraic ℚ (qEval (algebraMap ℚ K A) j (Qmap (algebraMap ℚ K) A z)):=by
    change IsAlgebraic ℚ (algebraMap ℚ K z.re+j*algebraMap ℚ K z.im)
    exact (hC _).add (hj.mul (hC _))
  have H(a:K)(ha:IsAlgebraic ℚ a):IsAlgebraic ℚ (evalTri (algebraMap ℚ K A) a j (Tmap (algebraMap ℚ K) A w)):=by
    change IsAlgebraic ℚ (qEval _ j (Qmap _ _ (w 0))+a*qEval _ j (Qmap _ _ (w 1))+a^2*qEval _ j (Qmap _ _ (w 2)))
    exact ((E j hj _).add (ha.mul (E j hj _))).add ((ha.pow 2).mul (E j hj _))
  intro i
  apply (E (-j) hj.neg eta).mul
  fin_cases i
  · exact H r hr
  · exact H s hs
  · exact H t ht
/-- Actual m/Delta pair admits a genuine nonzero rational direction
    polynomial; no low-dimensional premise remains for this pair. -/
theorem physical_pair_direction (d A:ℚ)(w:Tri A)(eta:Q A)(hd:d≠0)(hA:A≠0)
    (he:QuadraticAlgebra.norm eta≠0)(hw:QuadraticAlgebra.norm (triNorm d A w)≠0)
    (a:Fin 6→ℚ)(ha:MvPolynomial.eval a (mP d A eta)≠0∨MvPolynomial.eval a (deltaP d A w eta)≠0):
    ∃ D:R,D≠0∧∀ h:Fin 6→ℚ,MvPolynomial.eval h D≠0→
      ∀ t:AlgebraicClosure ℚ,
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun i=>algebraMap ℚ _ (a i)+t*algebraMap ℚ _ (h i)) (mP d A eta)≠0∨
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun i=>algebraMap ℚ _ (a i)+t*algebraMap ℚ _ (h i)) (deltaP d A w eta)≠0:=by
  let g:Fin 2→R:=![mP d A eta,deltaP d A w eta]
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
    have hm:=hx 0
    change MvPolynomial.eval₂ φ x (mP d A eta)=0 at hm
    rw [MvPolynomial.eval₂_eq_eval_map,map_m,actual_m] at hm
    have hD:=hx 1
    change MvPolynomial.eval₂ φ x (deltaP d A w eta)=0 at hD
    rw [MvPolynomial.eval₂_eq_eval_map,map_delta,actual_delta] at hD
    exact physical_boundary (φ d) (φ A) j r s t hS hP hr hs ht hj hj0 h1 h2 h3
      (isAlgebraic_algebraMap A) hcj hcr hcs hct wO etaO x heO hk hl hkC hlC hm hD
  obtain ⟨D,hD,H⟩:=direction_for_list a g Hbase Hbad
  refine ⟨D,hD,?_⟩
  intro h hh t
  obtain ⟨i,Hi⟩:=H h hh t
  fin_cases i
  · exact Or.inl Hi
  · exact Or.inr Hi
#print axioms map_delta
#print axioms fixed_isAlg
#print axioms physical_pair_direction
end D5AtlasRawPairDirection


