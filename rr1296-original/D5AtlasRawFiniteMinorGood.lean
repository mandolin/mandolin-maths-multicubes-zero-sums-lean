import D5AtlasRawIntegralPolys
namespace D5AtlasRawFiniteMinorGood
open Matrix D5AtlasRawMulMat D5AtlasRawDeltaTorus D5AtlasRawBoundaryDim
open D5AtlasRawPhysicalTorus D5PhasePolynomial D5SixNormBridge D5PhaseBaseChange QuadraticAlgebra
open D5AtlasRawFiniteNoRootPremise D5AtlasRawSplitRoots
variable {K:Type}[Field K]
/-- Proper determinant witness gives an actual one of 36 minors:
    all minors zero would give adjugate zero, impossible. -/
theorem exists_minor (B:Matrix (Fin 6) (Fin 6) K)(hB:B.det≠0):
    ∃ i j:Fin 6,(B.submatrix i.succAbove j.succAbove).det≠0:=by
  by_contra! H
  have HA:B.adjugate=0:=by
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix,H,mul_zero]
    rfl
  have E:=Matrix.mul_adjugate B
  rw [HA,mul_zero] at E
  have E0:=congrArg (fun M:Matrix (Fin 6) (Fin 6) K=>M 0 0) E
  apply hB
  simpa using E0.symm
theorem split_det_from_norm (d A j r s t:K)(hsum:r+s+t=0)(hpair:r*s+r*t+s*t=0)
    (hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h2:(2:K)≠0)(h1:s-r≠0)(htr:t-r≠0)(h3:t-s≠0)
    (w:Tri A)(eta:D5SixNormBridge.Q A)(x:Fin 6→K)
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0):
    (mulMat d A x).det≠0:=by
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  let S:=evMat j r s t
  let B:=mulMat d A x
  let D:=Matrix.diagonal (tuple u v)
  have H:=split_matrix d A j r s t hr hs ht hj x
  change S*B=D*S at H
  have Hp:=physical_monomials d A j r s t hsum hpair hr hs ht hj w eta x
  have Hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)=QuadraticAlgebra.norm eta*M u v:=Hp.1
  have HM:M u v≠0:=fun E=>hm (by rw [Hm,E,mul_zero])
  have Hb:D.det=M u v:=by
    unfold D
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_succ,tuple,M] <;> ring
  have HS:S.det≠0:=evMat_det A j r s t hj0 h2 h1 htr h3
  intro E
  have Hd:=congrArg Matrix.det H
  rw [Matrix.det_mul,Matrix.det_mul,show B.det=0 from E,mul_zero,Hb] at Hd
  exact mul_ne_zero HM HS Hd.symm
/-- No splitting-root hypotheses on the original field. Base change
    to its algebraic closure, then pull determinant nonvanishing
    back to the original actual matrix. -/
theorem det_from_norm (d A:K)(hd:d≠0)(hA:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (w:Tri A)(eta:D5SixNormBridge.Q A)(x:Fin 6→K)
    (hm:QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0):
    (mulMat d A x).det≠0:=by
  let φ:K→+*AlgebraicClosure K:=algebraMap K _
  have H(a:K)(ha:a≠0):φ a≠0:=fun E=>ha (φ.injective (by simpa using E))
  have h2':(2:AlgebraicClosure K)≠0:=by simpa only [map_ofNat] using H 2 h2
  have h3':(3:AlgebraicClosure K)≠0:=by simpa only [map_ofNat] using H 3 h3
  obtain ⟨j,r,s,t,hj,hj0,hr,hs,ht,hS,hP,h1,htr,h3''⟩:=split_roots (φ d) (φ A) (H d hd) (H A hA) h3'
  have hm':QuadraticAlgebra.norm (lambdaPoly (φ d) (φ A) (Qmap φ A eta) (fun i=>φ (x i)))≠0:=by
    rw [←lambda_base_change,D5AtlasRawFiniteNoRootPremise.norm_map]
    exact H _ hm
  have hD:=split_det_from_norm (φ d) (φ A) j r s t hS hP hr hs ht hj hj0 h2' h1 htr h3'' (Tmap φ A w) (Qmap φ A eta) (fun i=>φ (x i)) hm'
  intro E
  apply hD
  rw [←mulMat_map]
  change (φ.mapMatrix (mulMat d A x)).det=0
  rw [←RingHom.map_det,E,map_zero]
/-- The same finite-field vector has m,e nonzero and an actual
    five-minor nonzero. No independent point per group. -/
theorem common_finite [Fintype K](d A:K)(w:Tri A)(eta:D5SixNormBridge.Q A)
    (hd:d≠0)(hA:A≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (he:QuadraticAlgebra.norm eta≠0)(hw:QuadraticAlgebra.norm (triNorm d A w)≠0)(hcard:9<Fintype.card K):
    ∃ x:Fin 6→K,QuadraticAlgebra.norm (lambdaPoly d A eta x)≠0∧
      (wPoly d A w eta x 2).re≠0∧
      ∃ i j:Fin 6,((mulMat d A x).submatrix i.succAbove j.succAbove).det≠0:=by
  obtain ⟨x,hm,hE,_⟩:=actual_common_no_roots d A w eta hd hA h2 h3 he hw hcard
  exact ⟨x,hm,hE,exists_minor _ (det_from_norm d A hd hA h2 h3 w eta x hm)⟩
#print axioms exists_minor
#print axioms split_det_from_norm
#print axioms det_from_norm
#print axioms common_finite
end D5AtlasRawFiniteMinorGood


