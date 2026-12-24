import D5AtlasRawSplitRoots
namespace D5AtlasRawFiniteNoRootPremise
open QuadraticAlgebra D5PhasePolynomial D5PhaseBaseChange D5SixNormBridge D5AtlasRawDeltaSplit D5AtlasRawDeltaSplitNorm
open D5AtlasRawCommonFinite D5AtlasRawPhysicalCover D5AtlasRawSplitRoots D5AtlasRawPhysicalTorus
variable {K L:Type*}[Field K][Field L]
theorem norm_map (f:K→+*L)(A:K)(q:Q A):
    QuadraticAlgebra.norm (Qmap f A q)=f (QuadraticAlgebra.norm q):=by
  simp [QuadraticAlgebra.norm_def,Qmap,map_add,map_sub,map_mul,map_neg]

/-- Fixed original η0 and wstar are units via their physical norm
    values, so every plus-root scaling constant is nonzero. -/
theorem fixed_scaling (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hj:j^2= -A)(w:Tri A)(eta:Q A)
    (he:QuadraticAlgebra.norm eta≠0)(hw:QuadraticAlgebra.norm (triNorm d A w)≠0):
    ∀ i,fixedPlus A j r s t w eta i≠0:=by
  have Eη:=qEval_pair A j hj eta
  have hη:qEval A (-j) eta≠0:=fun H=>he (by rw [H,mul_zero] at Eη;exact Eη.symm)
  have hst:s+t= -r:=by linear_combination hsum
  have hp:s*t=r^2:=by linear_combination hpair-r*hsum
  have E:=qEval_pair A j hj (triNorm d A w)
  have hN:qEval A j (triNorm d A w)≠0:=fun H=>hw (by rw [H,zero_mul] at E;exact E.symm)
  rw [qEval_norm d A r s t j hst hp hr hj] at hN
  intro i
  apply mul_ne_zero hη
  change evalThree A j r s t w i≠0
  fin_cases i
  · exact fun E=>hN (by rw [show evalTri A r j w=0 from E,zero_mul,zero_mul])
  · exact fun E=>hN (by rw [show evalTri A s j w=0 from E,mul_zero,zero_mul])
  · exact fun E=>hN (by rw [show evalTri A t j w=0 from E,mul_zero])

/-- Actual finite-field common point with no supplied roots:
    only original d,A nonzero and fixed η,wstar norm units,
    and characteristic not 2 or 3. These are exactly the
    unit conditions in the excluded finite S3 set. -/
theorem actual_common_no_roots [Fintype K](d A:K)(w:Tri A)(eta:Q A)
    (hd:d≠0)(hA:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (he:QuadraticAlgebra.norm eta≠0)(hw:QuadraticAlgebra.norm (triNorm d A w)≠0)
    (hcard:9<Fintype.card K):
    ∃ x:Fin 6→K,QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0∧
      (wPoly d A w eta x 2).re≠0∧IsUnit (D5ActualGuard.mkSix d A x):=by
  let f:K→+*AlgebraicClosure K:=algebraMap K _
  have H (a:K)(ha:a≠0):f a≠0:=fun E=>ha (f.injective (by simpa using E))
  have h2':(2:AlgebraicClosure K)≠0:=by simpa only [map_ofNat] using H 2 h2
  have h3':(3:AlgebraicClosure K)≠0:=by simpa only [map_ofNat] using H 3 h3
  obtain ⟨j,r,s,t,hj,hj0,hr,hs,ht,hS,hP,h1,htr,hts⟩:=split_roots (f d) (f A) (H d hd) (H A hA) h3'
  have he':QuadraticAlgebra.norm (Qmap f A eta)≠0:=by rw [norm_map];exact H _ he
  have hw':QuadraticAlgebra.norm (triNorm (f d) (f A) (Tmap f A w))≠0:=by
    rw [←Tmap_norm,norm_map];exact H _ hw
  have hplus:=fixed_scaling (f d) (f A) j r s t hS hP hr hj (Tmap f A w) (Qmap f A eta) he' hw'
  exact actual_common_good f d A w eta j r s t hS hP hr hs ht hj hj0 h2' h3' h1 htr hts he' hplus hcard
#print axioms actual_common_no_roots
end D5AtlasRawFiniteNoRootPremise

