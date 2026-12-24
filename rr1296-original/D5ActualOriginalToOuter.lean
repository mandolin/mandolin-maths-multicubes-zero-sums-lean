import D5ActualOriginalToNorm
import D5ActualWOuter
namespace D5ActualOriginalToOuter
open D5ActualOriginalToNorm D5ActualWOuter D5FiveOpenRankBase D5FiveOpenSecant D5RayFirstGlobalWitness D5RayMove
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial D5ActualCommonScale D5PhaseSync D5PhaseVectorReplay D5LocalPhaseFamily
open D5OuterPrecisionRecover D5GlobalPhaseTransfer D5GlobalIntegralSync D5SmallSameTarget D5PhaseReplay D5ActualGuard D5GlobalPhaseExact D5NormalizedPhase D5OuterLocalBridge
open D5RaySelectionInterface D5HasseSeedFromAllPlaces D5ActualAllPlaces D5HasseFromActualPlaces D5NormCoeffExact D5ResidueCubic D5HasseSeedCoeffs
/-- Every actual nonzero original integer P has one coherent chain
    through its three raw moves into one W and one norm witness,
    then one common phase/positive R/integer δ plus eight true outer
    integer coordinates. Selected prime-power residues are all of
    genuine PhaseAt witnesses for that SAME W. Additional GoodFive,
    Unit23 and slot conditions are not asserted by this theorem. -/
theorem original_to_outer (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)(ps:List PrimePlace)(n:PrimePlace→ℕ)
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
      ∃ Q0:Fin 5→ℤ,(∀ i,YInt (P0 0) (P0 1) (P0 2) (P0 3) (P0 4) a b i=d1*Q0 i)∧Q0 0+Q0 2≠0∧
      ∃ a2 k2 d2:ℤ,a2≠0∧0<d2∧a2^2+(Q0 1+Q0 4)*(Q0 0+Q0 2)*k2^2≠0∧
      ∃ W:Fin 5→ℤ,(∀ i,secondW Q0 a2 k2 i=d2*W i)∧
        W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0∧
        let U:ℚ:=W 0+W 2
        let V:ℚ:=W 1+W 3
        let X:ℚ:=W 0-W 2
        let Y:ℚ:=W 1-W 3
        let Z:ℚ:=W 4
        let d:= -(U^3+V^3)/4
        let c:ℚ:= -4/3
        U≠0∧V≠0∧U+V≠0∧Z≠0∧U^3+V^3+4*Z^3≠0∧RayConditions d U V c Z∧
        ∃ w:Tri (U*V),mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=beta d (U*V) (c*V) Z∧
        ∃ x:(∀ p:PrimePlace,Fin 8→ℤ_[p.val]),(∀ p,PhaseAt p d U V c Z X Y (x p))∧
        ∃ eta:Q (U*V),IsUnit eta∧∃ R:ℕ,0<R∧∃ δ:Fin 6→ℤ,
          IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ)))∧
          ∃ W':Tri (U*V),∃ l:Q (U*V),∃ z:Fin 8→ℤ,
            globalVec d (U*V) (R:ℚ) w eta δ=targetVec (U*V) W' l ∧
            (∀ i,(z i:ℚ)=decodeQ V (targetVec (U*V) W' l) i) ∧
            (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,
              PadicInt.toZModPow (n p) (z i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i)) ∧
            (mkSix d (U*V) (triCoords (U*V) W'))*star (mkSix d (U*V) (triCoords (U*V) W'))=
              (scalar d (U*V) l*star (scalar d (U*V) l))*beta d (U*V) (c*V) Z ∧
            sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W'))=(l*star l)*l*((QuadraticAlgebra.C (c*V):Q (U*V))*⟨V*Y,X⟩):=by
  obtain ⟨t,ht,hB,d0,hd0,P0,H0,a,b,d1,ha,hd1,hD,Q0,hY,hQ,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,hU,hV,hS,hZ,hN,hRay,w,hBase⟩:=
    original_to_norm law P hP hC hRec hEmb hHasse
  have hUz:W 0+W 2≠0:=by exact_mod_cast hU
  have hVz:W 1+W 3≠0:=by exact_mod_cast hV
  have hSz:(W 0+W 2)+(W 1+W 3)≠0:=by exact_mod_cast hS
  have hNz:(W 0+W 2)^3+(W 1+W 3)^3+4*W 4^3≠0:=by exact_mod_cast hN
  obtain ⟨x,hx,eta,he,R,hR,δ,hδ,W',l,z,hVec,hInt,hRes,hNorm,hSix⟩:=same_W_outer W ps n hCW hUz hVz hSz hNz w hBase
  exact ⟨t,ht,hB,d0,hd0,P0,H0,a,b,d1,ha,hd1,hD,Q0,hY,hQ,a2,k2,d2,ha2,hd2,hD2,W,hW,hCW,hU,hV,hS,hZ,hN,hRay,w,hBase,x,hx,eta,he,R,hR,δ,hδ,W',l,z,hVec,hInt,hRes,hNorm,hSix⟩
#print axioms original_to_outer
end D5ActualOriginalToOuter
