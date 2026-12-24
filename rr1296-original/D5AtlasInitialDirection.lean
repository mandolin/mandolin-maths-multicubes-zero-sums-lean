import D5AtlasInitialDirectionTrdeg
import D5AtlasRawFractionBezout
namespace D5AtlasInitialDirection
open Polynomial
abbrev R:=MvPolynomial (Fin 3) ℚ
abbrev F:=FractionRing R
abbrev O:=AlgebraicClosure F
noncomputable def univLine (a:Fin 3→ℚ)(f:R):R[X]:=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun i=>Polynomial.C (MvPolynomial.C (a i))+Polynomial.X*Polynomial.C (MvPolynomial.X i)) f
theorem eval_univLine {K:Type}[Field K][Algebra ℚ K](φ:R→ₐ[ℚ]K)(a:Fin 3→ℚ)(f:R)(t:K):
    eval₂ φ.toRingHom t (univLine a f)=
      MvPolynomial.eval₂ (algebraMap ℚ K) (fun i=>algebraMap ℚ K (a i)+t*φ (MvPolynomial.X i)) f:=by
  change eval₂RingHom φ.toRingHom t
    (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C) _ f)=_
  rw [MvPolynomial.eval₂_comp_left]
  have H:(eval₂RingHom φ.toRingHom t).comp (Polynomial.C.comp MvPolynomial.C)=algebraMap ℚ K:=by
    ext r
    simp [φ.commutes]
  rw [H]
  congr 1
  funext i
  change eval₂ φ.toRingHom t (Polynomial.C (MvPolynomial.C (a i))+Polynomial.X*Polynomial.C (MvPolynomial.X i))=_
  rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_C,Polynomial.eval₂_X]
  simp [φ.commutes]
noncomputable def directionMap:R→ₐ[ℚ] O:=
  (IsScalarTower.toAlgHom ℚ F O).comp (IsScalarTower.toAlgHom ℚ R F)
theorem direction_independent:AlgebraicIndependent ℚ (fun i:Fin 3=>directionMap (MvPolynomial.X i)):=by
  exact (AlgHom.algebraicIndependent_iff directionMap (by
    intro x y E
    apply IsFractionRing.injective R F
    apply FaithfulSMul.algebraMap_injective F O
    exact E)).mpr
    (MvPolynomial.algebraicIndependent_X (Fin 3) ℚ)
/-- From a proved trdeg<=1 description of every bad point on the
    actual list, derive a nonzero polynomial in the three direction
    entries whose nonzero specialization avoids all bad points. -/
theorem direction_for_list {k:ℕ}(a:Fin 3→ℚ)(f:Fin k→R)
    (ha:∃ i,MvPolynomial.eval a (f i)≠0)
    (hbad:∀ x:Fin 3→O,(∀ i,MvPolynomial.eval₂ (algebraMap ℚ O) x (f i)=0)→
      ∃ L:IntermediateField ℚ O,Algebra.trdeg ℚ L≤1∧∀ i,x i∈L):
    ∃ D:R,D≠0∧∀ h:Fin 3→ℚ,MvPolynomial.eval h D≠0→
      ∀ t:AlgebraicClosure ℚ,∃ i,
        MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun z=>algebraMap ℚ _ (a z)+t*algebraMap ℚ _ (h z)) (f i)≠0:=by
  classical
  let g:Fin k→R[X]:=fun i=>univLine a (f i)
  have Hroot(t:O):∃ i,
      eval₂ ((algebraMap F O).comp (algebraMap R F)) t (g i)≠0:=by
    by_contra! H
    have E(i:Fin k):MvPolynomial.eval₂ (algebraMap ℚ O)
       (fun z=>algebraMap ℚ O (a z)+t*directionMap (MvPolynomial.X z)) (f i)=0:=by
      rw [←eval_univLine directionMap a (f i) t]
      exact H i
    by_cases ht:t=0
    · obtain ⟨i,hi⟩:=ha
      have Ei:=E i
      simp only [ht,zero_mul,add_zero] at Ei
      have HH:=MvPolynomial.eval₂_comp_left (algebraMap ℚ O) (RingHom.id ℚ) a (f i)
      have hzero:algebraMap ℚ O (MvPolynomial.eval a (f i))=0:=HH.trans Ei
      exact hi ((algebraMap ℚ O).injective (by simpa only [map_zero] using hzero))
    · obtain ⟨L,hL,hx⟩:=hbad _ E
      exact D5AtlasInitialDirectionTrdeg.no_low3_on_line a _ direction_independent t ht L hL hx
  obtain ⟨b,D,hD,hb⟩:=D5AtlasRawFractionBezout.coefficient_list_bezout (R := R) (K := F) g Hroot
  refine ⟨D,hD,?_⟩
  intro h hh t
  by_contra! H
  let φ:R→ₐ[ℚ] AlgebraicClosure ℚ:=MvPolynomial.aeval (fun i=>algebraMap ℚ _ (h i))
  let E:=eval₂RingHom φ.toRingHom t
  have H0(i:Fin k):E (g i)=0:=by
    change eval₂ φ.toRingHom t (univLine a (f i))=0
    rw [eval_univLine]
    simpa [φ] using H i
  have HE:=congrArg E hb
  simp only [map_sum,map_mul,H0,mul_zero,Finset.sum_const_zero] at HE
  have HH:φ D≠0:=by
    intro H
    have Eq : (algebraMap ℚ (AlgebraicClosure ℚ)) (MvPolynomial.eval h D)=φ D :=
      MvPolynomial.eval₂_comp_left (algebraMap ℚ _) (RingHom.id ℚ) h D
    exact hh ((algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa only [H,map_zero] using Eq))
  apply HH
  change 0=eval₂ φ.toRingHom t (C D) at HE
  rw [eval₂_C] at HE
  exact HE.symm
#print axioms eval_univLine
#print axioms direction_independent
#print axioms direction_for_list
end D5AtlasInitialDirection




