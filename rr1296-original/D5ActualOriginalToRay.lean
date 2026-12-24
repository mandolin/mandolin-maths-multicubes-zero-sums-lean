import D5ActualFiveOpen
import D5ActualTwoRayPrepare
namespace D5ActualOriginalToRay
open D5ActualFiveOpen D5ActualTwoRayPrepare D5FiveOpenRankBase D5FiveOpenSecant D5RaySelectionInterface D5HasseSeedFromAllPlaces D5ActualAllPlaces D5RayFirstGlobalWitness D5RayMove

/-- Arbitrary nonzero original integer P, not a chosen open point.
    One of the actual 97 secants reaches the input of the two ray
    moves. The three actual raw-to-primitive scalar identities are
    retained, same original target through all primes. -/
theorem original_to_ray (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)
    (hP:∃ i,P i≠0)(hC:cubic P=0)
    (hRec:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      p=2∨p=3→LocalRec p):
    ∃ t:ℕ,t≤96∧B (A (t:ℤ)) P≠0∧
      ∃ d0:ℤ,0<d0∧∃ P0:Fin 5→ℤ,(∀ i,T (A (t:ℤ)) P i=d0*P0 i)∧
      ∃ a b d1:ℤ,a≠0∧0<d1∧(P0 0+P0 1)*a^2+(P0 2+P0 3)*b^2≠0∧
      ∃ Q:Fin 5→ℤ,(∀ i,YInt (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) a b i=d1*Q i)∧Q 0+Q 2≠0∧
      ∃ a2 k2 d2:ℤ,a2≠0∧0<d2∧a2^2+(Q 1+Q 4)*(Q 0+Q 2)*k2^2≠0∧
      ∃ W:Fin 5→ℤ,(∀ i,secondW Q a2 k2 i=d2*W i)∧
        W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0∧
        let U:=W 0+W 2
        let V:=W 1+W 3
        let Z:=W 4
        U≠0∧V≠0∧U+V≠0∧U^3+V^3+4*Z^3≠0∧
        RayConditions (-((U:ℚ)^3+(V:ℚ)^3)/4) (U:ℚ) (V:ℚ) (-4/3) (Z:ℚ):=by
  obtain ⟨t,ht,hB,d0,hd0,P0,c,H0,hPrim,hC0,hu,hv,hs,hyw,hK⟩:=choose_actual_integer P hP hC
  have EP:(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→ℤ)=P0:=by funext i;fin_cases i <;> rfl
  have hPrim':∑ i,c i*(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→ℤ) i=1:=by rw [EP];exact hPrim
  have hC0':P0 0^3+P0 1^3+P0 2^3+P0 3^3+P0 4^3=0:=by
    simp only [cubic,Fin.sum_univ_succ,Fin.sum_univ_zero] at hC0
    change P0 0^3+(P0 1^3+(P0 2^3+(P0 3^3+(P0 4^3+0))))=0 at hC0
    linear_combination hC0
  obtain ⟨a,b,d1,ha,hd1,hD,Q,hY,hQ,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,hU,hV,hS,hN,hRay⟩:=
    both_prepare law (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) c hC0' hPrim' hu hv hs hyw hK hRec
  exact ⟨t,ht,hB,d0,hd0,P0,H0,a,b,d1,ha,hd1,hD,Q,hY,hQ,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,hU,hV,hS,hN,hRay⟩
#print axioms original_to_ray
end D5ActualOriginalToRay
