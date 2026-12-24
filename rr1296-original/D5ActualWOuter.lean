import D5ActualWNormSeed
import D5SameHasseIntegerOuter
namespace D5ActualWOuter
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5ActualCommonScale D5PhaseSync D5PhaseVectorReplay D5LocalPhaseFamily
open D5OuterPrecisionRecover D5GlobalPhaseTransfer D5GlobalIntegralSync D5SmallSameTarget
open D5PhaseReplay D5ActualGuard D5GlobalPhaseExact D5NormalizedPhase D5OuterLocalBridge D5SameHasseIntegerOuter
/-- Actual W's existing global norm witness supplies one common
    rational phase eta, actual common integer R and six integer
    delta coordinates, and true integer eight-coordinate outer
    vector, preserving genuine PhaseAt data at all selected primes.
    This does not assert any additional GoodFive/Unit23 guards. -/
theorem same_W_outer (W:Fin 5→ℤ)(ps:List PrimePlace)(n:PrimePlace→ℕ)
    (hC:W 0^3+W 1^3+W 2^3+W 3^3+W 4^3=0)
    (hU:W 0+W 2≠0)(hV:W 1+W 3≠0)(hS:(W 0+W 2)+(W 1+W 3)≠0)
    (hN:(W 0+W 2)^3+(W 1+W 3)^3+4*W 4^3≠0)
    (w:Tri (((W 0:ℚ)+W 2)*((W 1:ℚ)+W 3)))
    (hBase:let U:ℚ:=W 0+W 2;let V:ℚ:=W 1+W 3;let d:= -(U^3+V^3)/4;let Z:ℚ:=W 4
      mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
        beta d (U*V) ((-4/3)*V) Z):
    let U:ℚ:=W 0+W 2
    let V:ℚ:=W 1+W 3
    let X:ℚ:=W 0-W 2
    let Y:ℚ:=W 1-W 3
    let Z:ℚ:=W 4
    let d:= -(U^3+V^3)/4
    let c:ℚ:= -4/3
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
        sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W'))=(l*star l)*l*(QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩):=by
  classical
  let U:ℚ:=W 0+W 2
  let V:ℚ:=W 1+W 3
  let X:ℚ:=W 0-W 2
  let Y:ℚ:=W 1-W 3
  let Z:ℚ:=W 4
  let d:= -(U^3+V^3)/4
  let c:ℚ:= -4/3
  have hU':U≠0:=by dsimp [U];exact_mod_cast hU
  have hV':V≠0:=by dsimp [V];exact_mod_cast hV
  have hS':U+V≠0:=by dsimp [U,V];exact_mod_cast hS
  have hN':U^3+V^3+4*Z^3≠0:=by dsimp [U,V,Z];exact_mod_cast hN
  have Hq:0<U^2-U*V+V^2:=by
    have hU2:0<U^2:=sq_pos_of_ne_zero hU'
    nlinarith [sq_nonneg (U-V),sq_nonneg V]
  have Hd:d≠0:=by
    unfold d
    apply div_ne_zero _ (by norm_num)
    apply neg_ne_zero.mpr
    rw [show U^3+V^3=(U+V)*(U^2-U*V+V^2) by ring]
    exact mul_ne_zero hS' (ne_of_gt Hq)
  have hD:4*d= -(U^3+V^3):=by unfold d;ring
  have hz:Z^3-d≠0:=by intro E;apply hN';linear_combination hD+4*E
  have hc:c≠0:=by unfold c;norm_num
  have HC:(W 0:ℚ)^3+(W 1:ℚ)^3+(W 2:ℚ)^3+(W 3:ℚ)^3+(W 4:ℚ)^3=0:=by exact_mod_cast hC
  have hconic:V*Y^2+U*X^2=c*(Z^3-d):=by
    dsimp [U,V,X,Y,Z,d,c]
    linear_combination (4/3:ℚ)*HC
  have hBase':mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=beta d (U*V) (c*V) Z:=hBase
  choose x hx using fun p=>same_target_any_p p d U V c Z X Y Hd hU' hV' hc hz hconic w hBase'
  obtain ⟨eta,he,R,hR,δ,hδ,W',l,z,hVec,hInt,hRes,hNorm,hSix⟩:=
    same_hasse_integer_outer ps d U V c Z X Y Hd hU' hV' hc hz hconic w hBase' x (fun p _=>hx p) n
  rw [hBase'] at hNorm
  exact ⟨x,hx,eta,he,R,hR,δ,hδ,W',l,z,hVec,hInt,hRes,hNorm,hSix⟩
#print axioms same_W_outer
end D5ActualWOuter
