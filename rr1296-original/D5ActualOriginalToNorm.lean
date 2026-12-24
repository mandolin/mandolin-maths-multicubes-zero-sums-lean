import D5ActualFiveOpen
import D5ActualFirstPrepare
import D5ActualSecondPrepareZ
import D5ActualWNormSeed
namespace D5ActualOriginalToNorm
open D5ActualFiveOpen D5ActualFirstPrepare D5ActualSecondPrepareZ D5ActualWNormSeed D5FiveOpenRankBase D5FiveOpenSecant
open D5RaySelectionInterface D5HasseSeedFromAllPlaces D5ActualAllPlaces D5RayFirstGlobalWitness D5RayMove D5RayFinalSameTarget
open Polynomial D5SixNormBridge D5NormCoeffExact D5OuterLocalBridge D5ResidueCubic D5HasseFromActualPlaces D5HasseSeedCoeffs D5PhasePolynomial D5ActualGuard D5PhaseReplay
/-- Any original nonzero integer P gives all three actual moves on the
    same target and the actual chosen W has a global norm witness.
    Deep selection, local reciprocity, canonical embeddings into
    completions and Hasse norm are explicit theorem parameters only. -/
theorem original_to_norm (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)
    (hP:∃ i,P i≠0)(hC:cubic P=0)
    (hRec:∀ (p:ℕ)(hp:p.Prime),letI:Fact p.Prime:=⟨hp⟩
      p=2∨p=3→LocalRec p)
    (hEmb:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
       HasPadicEmbeddings f)
    (hHasse:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
       HasseNormLaw f):
    ∃ t:ℕ,t≤96∧B (A (t:ℤ)) P≠0∧
      ∃ d0:ℤ,0<d0∧∃ P0:Fin 5→ℤ,(∀ i,T (A (t:ℤ)) P i=d0*P0 i)∧
      ∃ a b d1:ℤ,a≠0∧0<d1∧(P0 0+P0 1)*a^2+(P0 2+P0 3)*b^2≠0∧
      ∃ Q:Fin 5→ℤ,(∀ i,YInt (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) a b i=d1*Q i)∧Q 0+Q 2≠0∧
      ∃ a2 k2 d2:ℤ,a2≠0∧0<d2∧a2^2+(Q 1+Q 4)*(Q 0+Q 2)*k2^2≠0∧
      ∃ W:Fin 5→ℤ,(∀ i,secondW Q a2 k2 i=d2*W i)∧
        W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0∧
        let U:ℚ:=W 0+W 2
        let V:ℚ:=W 1+W 3
        let Z:ℚ:=W 4
        let d:= -(U^3+V^3)/4
        U≠0∧V≠0∧U+V≠0∧Z≠0∧U^3+V^3+4*Z^3≠0∧
        RayConditions d U V (-4/3) Z ∧
        ∃ w:Tri (U*V),mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
          beta d (U*V) ((-4/3)*V) Z:=by
  obtain ⟨t,ht,hB,d0,hd0,P0,c,H0,hPrim,hC0,hu,hv,hs,hyw,hK⟩:=choose_actual_integer P hP hC
  have EP:(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→ℤ)=P0:=by funext i;fin_cases i <;> rfl
  have hPrim':∑ i,c i*(![P0 0,P0 1,P0 2,P0 3,P0 4]:Fin 5→ℤ) i=1:=by rw [EP];exact hPrim
  have hC0':P0 0^3+P0 1^3+P0 2^3+P0 3^3+P0 4^3=0:=by
    simp only [cubic,Fin.sum_univ_succ,Fin.sum_univ_zero] at hC0
    change P0 0^3+(P0 1^3+(P0 2^3+(P0 3^3+(P0 4^3+0))))=0 at hC0
    linear_combination hC0
  obtain ⟨a,b,d1,ha,hd1,hD,Q,cQ,hY,hPriQ,hCQ,hQ,hA,hv',hK',hAt⟩:=
    first_prepare law (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) c hC0' hPrim' hu hv hs hyw hK
  obtain ⟨a2,k2,d2,ha2,hd2,hD2,W,cW,hW,hPriW,hCW,hU,hV,hS,hN,hZ,hAtW⟩:=
    second_prepare_Z law Q hCQ hQ hA hv' hK' hAt
  let U:ℚ:=W 0+W 2
  let V:ℚ:=W 1+W 3
  let Z:ℚ:=W 4
  let d:= -(U^3+V^3)/4
  have hRay:RayConditions d U V (-4/3) Z:=by
    have H:=final_ray_conditions W (W 0+W 2) (W 1+W 3) (W 4) d (-4/3) rfl rfl rfl hU hV (by simp [d,U,V,Int.cast_add];ring) rfl hAtW hRec
    simpa only [U,V,Z,Int.cast_add] using H
  have hNorm:=same_W_seed W hCW hU hV hS hZ hN hRay hEmb hHasse
  refine ⟨t,ht,hB,d0,hd0,P0,H0,a,b,d1,ha,hd1,hD,Q,hY,hQ,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,?_,?_,?_,?_,?_,hRay,hNorm⟩
  · exact_mod_cast hU
  · exact_mod_cast hV
  · exact_mod_cast hS
  · exact_mod_cast hZ
  · exact_mod_cast hN
#print axioms original_to_norm
end D5ActualOriginalToNorm
