import D5AtlasInitialFamilyDim
import D5AtlasInitialDirection
namespace D5AtlasInitialFamilyDirection
open D5AtlasInitialFamily D5AtlasInitialFamilyDim D5AtlasInitialBoundaryDim D5AtlasInitialDirection
open D5AtlasRawInitialActual D5AtlasRawGuardGrid
/-- Same actual P, all seven literal lists, one nonzero direction
criterion. Only DQGate (dimension transfer) remains explicit. -/
theorem direction_actual (P:Fin 5→ℚ)(a:Fin 3→ℚ)
    (hGuard:scalarGuard P (a 0) (a 1) (a 2)≠0)
    (hC:cube (fun i=>algebraMap ℚ O (P i))=0)
    (h01:algebraMap ℚ O (P 0)≠algebraMap ℚ O (P 1))
    (h02:algebraMap ℚ O (P 0)≠algebraMap ℚ O (P 2))
    (hOpp:∀ i j:Fin 5,i≠j→algebraMap ℚ O (P i)+algebraMap ℚ O (P j)≠0)
    (hDQ:DQGate (fun i=>algebraMap ℚ O (P i))):
    ∃ D:R,D≠0∧∀ h:Fin 3→ℚ,MvPolynomial.eval h D≠0→
      ∀ t:AlgebraicClosure ℚ,∀ l:Fin 7,∃ i:Fin 3,
       MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ))
          (fun z=>algebraMap ℚ _ (a z)+t*algebraMap ℚ _ (h z)) (famPoly P l i)≠0:=by
  classical
  have HA(l:Fin 7):∃ i,MvPolynomial.eval a (famPoly P l i)≠0:=by
    obtain ⟨i,hi⟩:=guard_good P (a 0) (a 1) (a 2) hGuard l
    refine ⟨i,?_⟩
    have E:=eval_fam (RingHom.id ℚ) P a l i
    change MvPolynomial.eval a (famPoly P l i)=family P (a 0) (a 1) (a 2) l i at E
    rwa [E]
  have Hlow (l:Fin 7)(x:Fin 3→O)(H:∀ i,MvPolynomial.eval₂ (algebraMap ℚ O) x (famPoly P l i)=0):
      ∃ L:IntermediateField ℚ O,Algebra.trdeg ℚ L≤1∧∀ i,x i∈L:=by
    have HG(i:Fin 3):family (fun i=>algebraMap ℚ O (P i)) (x 0) (x 1) (x 2) l i=0:=by
      rw [←eval_fam (algebraMap ℚ O) P x l i];exact H i
    obtain ⟨L,hL,h0,h1,h2⟩:=family_low P (x 0) (x 1) (x 2) hC h01 h02 hOpp hDQ l HG
    exact ⟨L,hL,by intro i;fin_cases i <;> assumption⟩
  have HD (l:Fin 7):=direction_for_list a (famPoly P l) (HA l) (Hlow l)
  choose d hd hDir using HD
  let D:=∏ l,d l
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun l _=>hd l),?_⟩
  intro h hh t l
  have H:MvPolynomial.eval h (d l)≠0:=by
    unfold D at hh
    rw [map_prod] at hh
    exact Finset.prod_ne_zero_iff.mp hh l (Finset.mem_univ l)
  exact hDir l h H t
#print axioms direction_actual
end D5AtlasInitialFamilyDirection
