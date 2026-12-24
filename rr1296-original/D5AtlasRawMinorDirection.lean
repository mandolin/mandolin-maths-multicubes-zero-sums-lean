import D5AtlasRawMulMat
namespace D5AtlasRawMinorDirection
open Matrix D5AtlasRawMulMat D5AtlasRawBoundaryDim D5AtlasRawSplitDim
open D5PhasePolynomial D5AtlasRawPhysicalTorus D5AtlasRawDeltaSplit D5AtlasRawSplitRoots
open D5AtlasRawGenericDirection
variable {K:Type}[Field K][CharZero K]
/-- Zero adjugate of a diagonal matrix is precisely the product
    obstruction requiring two distinct zero diagonal entries. -/
theorem diag_two_zeros (v:Fin 6→K)(hv:(Matrix.diagonal v).adjugate=0):
    ∃ i j:Fin 6,i≠j∧v i=0∧v j=0:=by
  rw [Matrix.adjugate_diagonal] at hv
  have H(i:Fin 6):∏ j∈Finset.univ.erase i,v j=0:=by
    have E:=congrArg (fun M:Matrix (Fin 6) (Fin 6) K=>M i i) hv
    simpa only [Matrix.diagonal_apply_eq,Matrix.zero_apply] using E
  obtain ⟨i,hi,hvi⟩:=Finset.prod_eq_zero_iff.mp (H 0)
  obtain ⟨j,hj,hvj⟩:=Finset.prod_eq_zero_iff.mp (H i)
  have hji:j≠i:=(Finset.mem_erase.mp hj).1
  exact ⟨i,j,Ne.symm hji,hvi,hvj⟩
/-- The actual physical rank-five bad locus has low coordinate
    transcendence degree, not merely a dimension analogy. -/
theorem physical_minors_dim (d A j r s t:K)(hr:r^3=d)(hs:s^3=d)(ht:t^3=d)(hj:j^2= -A)
    (hj0:j≠0)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (hAC:IsAlgebraic ℚ A)(hjC:IsAlgebraic ℚ j)(hrC:IsAlgebraic ℚ r)(hsC:IsAlgebraic ℚ s)(htC:IsAlgebraic ℚ t)
    (x:Fin 6→K)(hM:∀ i j:Fin 6,((mulMat d A x).submatrix i.succAbove j.succAbove).det=0):
    ∃ L:IntermediateField ℚ K,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
  let u:=evalThree A j r s t (inputTri A x)
  let v:=evalThree A (-j) r s t (inputTri A x)
  have H:=adjugate_split_zero d A j r s t hr hs ht hj hj0 (by norm_num) h1 h2 h3 x hM
  obtain ⟨i,j',hij,hi,hj'⟩:=diag_two_zeros (tuple u v) H
  obtain ⟨L,hL,hC,hU,hV⟩:=tuple_fields u v i j' hij hi hj'
  exact ⟨L,hL,original_in_field L A j r s t (hC _ hAC) (hC _ hjC) (hC _ hrC) (hC _ hsC) (hC _ htC) hj0 h1 h2 h3 x hU hV⟩
noncomputable def minorP (d A:ℚ)(i j:Fin 6):R:=
  ((mulMat (MvPolynomial.C d) (MvPolynomial.C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).det
theorem actual_minor_eval {K:Type}[Field K][Algebra ℚ K](d A:ℚ)(x:Fin 6→K)(i j:Fin 6):
    MvPolynomial.eval₂ (algebraMap ℚ K) x (minorP d A i j)=
      ((mulMat (algebraMap ℚ K d) (algebraMap ℚ K A) x).submatrix i.succAbove j.succAbove).det:=by
  change (MvPolynomial.eval₂Hom (algebraMap ℚ K) x)
    (((mulMat (MvPolynomial.C d) (MvPolynomial.C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).det)=_
  rw [RingHom.map_det]
  change (((mulMat (MvPolynomial.C d) (MvPolynomial.C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).map (MvPolynomial.eval₂Hom (algebraMap ℚ K) x)).det=_
  rw [←Matrix.submatrix_map]
  rw [mulMat_map]
  simp
noncomputable def idx:Fin 36 ≃ Fin 6×Fin 6:=(Fintype.equivFinOfCardEq (by simp)).symm
noncomputable def minorList (d A:ℚ)(i:Fin 36):R:=minorP d A (idx i).1 (idx i).2
theorem physical_minor_direction (d A:ℚ)(hd:d≠0)(hA:A≠0)
    (a:Fin 6→ℚ)(ha:∃ i j:Fin 6,MvPolynomial.eval a (minorP d A i j)≠0):
    ∃ D:R,D≠0∧∀ h:Fin 6→ℚ,MvPolynomial.eval h D≠0→
      ∀ t:AlgebraicClosure ℚ,∃ i j:Fin 6,
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun z=>algebraMap ℚ _ (a z)+t*algebraMap ℚ _ (h z)) (minorP d A i j)≠0:=by
  have Hbase:∃ i,MvPolynomial.eval a (minorList d A i)≠0:=by
    obtain ⟨i,j,H⟩:=ha
    exact ⟨idx.symm (i,j),by simpa [minorList] using H⟩
  have Hbad(x:Fin 6→O)(hx:∀ i,MvPolynomial.eval₂ (algebraMap ℚ O) x (minorList d A i)=0):
      ∃ L:IntermediateField ℚ O,Algebra.trdeg ℚ L≤4∧∀ i,x i∈L:=by
    let φ:ℚ→+*O:=algebraMap ℚ O
    obtain ⟨j,r,s,t,hj,hj0,hr,hs,ht,hS,hP,h1,h2,h3⟩:=split_roots (φ d) (φ A) (fun E=>hd (φ.injective (by simpa using E))) (fun E=>hA (φ.injective (by simpa using E))) (by norm_num)
    have hcj:IsAlgebraic ℚ j:=root_constant (-A) j 2 (by decide) (by rw [hj,map_neg])
    have hcr:IsAlgebraic ℚ r:=root_constant d r 3 (by decide) hr
    have hcs:IsAlgebraic ℚ s:=root_constant d s 3 (by decide) hs
    have hct:IsAlgebraic ℚ t:=root_constant d t 3 (by decide) ht
    have HM:∀ i j:Fin 6,((mulMat (φ d) (φ A) x).submatrix i.succAbove j.succAbove).det=0:=by
      intro i' j'
      have H:=hx (idx.symm (i',j'))
      have H':MvPolynomial.eval₂ φ x (minorP d A i' j')=0:=by simpa [minorList] using H
      rw [actual_minor_eval] at H'
      exact H'
    exact physical_minors_dim (φ d) (φ A) j r s t hr hs ht hj hj0 h1 h2 h3
       (isAlgebraic_algebraMap A) hcj hcr hcs hct x HM
  obtain ⟨D,hD,H⟩:=direction_for_list a (minorList d A) Hbase Hbad
  refine ⟨D,hD,?_⟩
  intro h hh t
  obtain ⟨i,Hi⟩:=H h hh t
  exact ⟨(idx i).1,(idx i).2,Hi⟩
#print axioms diag_two_zeros
#print axioms physical_minors_dim
#print axioms actual_minor_eval
#print axioms physical_minor_direction
end D5AtlasRawMinorDirection


