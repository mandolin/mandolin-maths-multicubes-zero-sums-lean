import D5GlobalIntegralSync
import D5SmallSameTarget
namespace D5SameHasseIntegerOuter
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5ActualCommonScale D5PhaseSync D5PhaseVectorReplay D5LocalPhaseFamily
open D5OuterPrecisionRecover D5GlobalPhaseTransfer D5GlobalIntegralSync D5SmallSameTarget
open D5PhaseReplay D5ActualGuard D5GlobalPhaseExact D5NormalizedPhase D5OuterLocalBridge

/-- Conditional only on the SAME original rational Hasse seed and original
    selected local data, the exact two global norm equations, ordinary
    integer original coordinates and prescribed residues hold together. -/
theorem same_hasse_integer_outer (ps:List PrimePlace)
    (d U V c Z X Y:ℚ)(hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (w:Tri (U*V))
    (hBase:mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) (c*V) Z)
    (x:∀ p:PrimePlace,Fin 8→ℤ_[p.val])(hAt:∀ p,p∈ps→PhaseAt p d U V c Z X Y (x p))
    (n:PrimePlace→ℕ):
    ∃ eta:Q (U*V),IsUnit eta ∧ ∃ R:ℕ,0<R ∧ ∃ δ:Fin 6→ℤ,
      IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ))) ∧
      ∃ W:Tri (U*V),∃ l:Q (U*V),∃ z:Fin 8→ℤ,
        globalVec d (U*V) (R:ℚ) w eta δ=targetVec (U*V) W l ∧
        (∀ i,(z i:ℚ)=decodeQ V (targetVec (U*V) W l) i) ∧
        (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∀ i,
          PadicInt.toZModPow (n p) (z i:ℤ_[p.val])=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i)) ∧
        (mkSix d (U*V) (triCoords (U*V) W))*star (mkSix d (U*V) (triCoords (U*V) W))=
          (scalar d (U*V) l*star (scalar d (U*V) l))*
          (mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))) ∧
        sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W))=(l*star l)*l*(QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩):=by
  classical
  let A:=U*V
  let H:Q A:=⟨V*Y,X⟩
  let H0:Q A:=QuadraticAlgebra.C (c*V)*H
  let wstar:=mkSix d A (triCoords A w)
  have hH:QuadraticAlgebra.norm H=(c*V)*(Z^3-d):=global_conic_Hnorm U V c Z X Y d hC
  letI:Infinite ℚ:=Infinite.of_injective (Nat.cast:ℕ→ℚ) Nat.cast_injective
  obtain ⟨hw,hh,eta,he,hphase⟩:=D5GlobalEtaSameTarget.eta0_same_W d A (c*V) Z (mul_ne_zero hU hV) (by norm_num) (mul_ne_zero hc hV) hZ H hH wstar hBase
  have Hphase:triNorm d A w*star eta=H0*eta:=by
    rw [←seed_norm]
    exact hphase
  choose y hy using fun p=>same_target_any_p p d U V c Z X Y hd hU hV hc hZ hC w hBase
  let t:∀ p:PrimePlace,Fin 8→ℤ_[p.val]:=fun p=>if p∈ps then x p else y p
  have ht:∀ p,PhaseAt p d U V c Z X Y (t p):=by
    intro p
    by_cases hp:p∈ps
    · simpa [t,hp] using hAt p hp
    · simpa [t,hp] using hy p
  obtain ⟨R,hR,δ,hδ,z,hz,hres⟩:=fixed_eta_integral_sync ps d U V c Z X Y hd hU hV w eta hw he hh Hphase hBase t ht n
  let W0:=wOut d A w eta (fun i=>(δ i:ℚ))
  let l0:=lambdaPoly d A eta (fun i=>(δ i:ℚ))
  have hphi:phi d A wstar=liftTri d A w:=by
    unfold wstar
    rw [phi_input,input_coords]
  have hExact:=actual_global_phase_norm d A wstar w hphi eta H0 he hphase (fun i=>(δ i:ℚ)) hδ
  have hScaled:=actual_phase_scale d A (R:ℚ)⁻¹ W0 wstar l0 H0 hExact.1 hExact.2
  let W:=triScale A (QuadraticAlgebra.C (R:ℚ)⁻¹) (wPoly d A w eta (fun i=>(δ i:ℚ)))
  let l:=QuadraticAlgebra.C (R:ℚ)⁻¹*l0
  have heq:globalVec d A (R:ℚ) w eta δ=targetVec A W l:=globalVec_repr d A (R:ℚ) w eta δ
  refine ⟨eta,he,R,hR,δ,hδ,W,l,z,heq,?_,?_,?_⟩
  · rw [←heq]
    exact hz
  · intro p hp
    simpa [t,hp] using hres p hp
  · unfold W
    rw [scaledW_repr]
    exact hScaled

#print axioms same_hasse_integer_outer
end D5SameHasseIntegerOuter

