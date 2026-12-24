import D5HasseSeedFromAllPlaces
import D5SameHasseIntegerOuter
namespace D5HasseToIntegerOuter
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5ActualCommonScale D5PhaseSync D5PhaseVectorReplay D5LocalPhaseFamily
open D5OuterPrecisionRecover D5GlobalPhaseTransfer D5GlobalIntegralSync D5SmallSameTarget
open D5PhaseReplay D5ActualGuard D5GlobalPhaseExact D5NormalizedPhase D5OuterLocalBridge
open D5HasseFromActualPlaces D5HasseSeedFromAllPlaces D5SameHasseIntegerOuter

theorem same_target_from_actual_places (ps:List PrimePlace)
    (d U V c Z X Y:ℚ)(hd:d≠0)(hU:U≠0)(hV:V≠0)(hZ:Z≠0)
    (hD:4*d= -(U^3+V^3))(hc:c= -4/3)(hz:d≠Z^3)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (hRay:RayConditions d U V c Z)
    (hEmb:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
      HasPadicEmbeddings f)
    (hHasse:∀ (f:Polynomial ℚ)(hf:Irreducible f),letI:Fact (Irreducible f):=⟨hf⟩
      HasseNormLaw f)
    (x:∀ p:PrimePlace,Fin 8→ℤ_[p.val])(hAt:∀ p,p∈ps→PhaseAt p d U V c Z X Y (x p))
    (n:PrimePlace→ℕ):
    ∃ w:Tri (U*V),∃ eta:Q (U*V),IsUnit eta ∧ ∃ R:ℕ,0<R ∧ ∃ δ:Fin 6→ℤ,
      IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ))) ∧
      ∃ W:Tri (U*V),∃ l:Q (U*V),∃ z:Fin 8→ℤ,
        globalVec d (U*V) (R:ℚ) w eta δ=targetVec (U*V) W l ∧
        (∀ i,(z i:ℚ)=decodeQ V (targetVec (U*V) W l) i) ∧
        (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,
          PadicInt.toZModPow (n p) (z i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i)) ∧
        (mkSix d (U*V) (triCoords (U*V) W))*star (mkSix d (U*V) (triCoords (U*V) W))=
          (scalar d (U*V) l*star (scalar d (U*V) l))*beta d (U*V) (c*V) Z ∧
        sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W))=(l*star l)*l*(QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩):=by
  have hcn:c≠0:=by rw [hc];norm_num
  have hz':Z^3-d≠0:=sub_ne_zero.mpr (Ne.symm hz)
  obtain ⟨w,hw⟩:=D5HasseSeedFromAllPlaces.seed d U V c Z X Y hd hU hV hZ hD hc hz hC hRay hEmb hHasse
  obtain ⟨eta,he,R,hR,δ,hδ,W,l,z,hVec,hInt,hRes,hNorm,hSix⟩:=
    same_hasse_integer_outer ps d U V c Z X Y hd hU hV hcn hz' hC w hw x hAt n
  rw [hw] at hNorm
  exact ⟨w,eta,he,R,hR,δ,hδ,W,l,z,hVec,hInt,hRes,hNorm,hSix⟩
#print axioms same_target_from_actual_places
end D5HasseToIntegerOuter
