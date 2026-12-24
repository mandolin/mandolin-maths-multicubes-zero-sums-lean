import D5PhaseSyncHasse
namespace D5NormalizedPhase
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5PhaseVectorReplay D5PhaseSync D5GlobalPhaseExact D5ActualGuard

theorem globalVec_repr (d A R:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ):
    globalVec d A R w eta x=
      targetVec A
        (triScale A (QuadraticAlgebra.C R⁻¹) (wPoly d A w eta (fun i=>(x i:ℚ))))
        (QuadraticAlgebra.C R⁻¹*lambdaPoly d A eta (fun i=>(x i:ℚ))):=by
  unfold globalVec
  rw [targetVec_scale]
  funext i
  rw [phaseVec_target,div_eq_mul_inv,mul_comm]

theorem scaledW_repr (d A t:ℚ)(w:Tri A)(eta:Q A)(x:Fin 6→ℤ):
    mkSix d A (triCoords A (triScale A (QuadraticAlgebra.C t)
      (wPoly d A w eta (fun i=>(x i:ℚ))))) =
      scalar d A (QuadraticAlgebra.C t)*wOut d A w eta (fun i=>(x i:ℚ)):=by
  apply phi_inj d A
  unfold wOut
  rw [phi_input,input_coords,map_mul,phi_scalar,phi_input,input_coords,lift_scale]

/-- The precise eight-coordinate rational vector used in the p-adic
    synchronization has true original global norm equations. -/
theorem normalized_global_exact (d A R:ℚ)(w:Tri A)(eta H0:Q A)(he:IsUnit eta)
    (hphase:triNorm d A w*star eta=H0*eta)
    (x:Fin 6→ℤ)(hx:IsUnit (mkSix d A (fun i=>(x i:ℚ)))):
    ∃ W:Tri A,∃ L:Q A,
      globalVec d A R w eta x=targetVec A W L ∧
      (mkSix d A (triCoords A W))*star (mkSix d A (triCoords A W))=
        (scalar d A L*star (scalar d A L))*
        (mkSix d A (triCoords A w)*star (mkSix d A (triCoords A w))) ∧
      sixNorm d A (mkSix d A (triCoords A W))=(L*star L)*L*H0:=by
  let Wstar:=mkSix d A (triCoords A w)
  have hphi:phi d A Wstar=liftTri d A w:=by unfold Wstar;rw [phi_input,input_coords]
  have hP:sixNorm d A Wstar*star eta=H0*eta:=by
    rw [D5GlobalPhaseTransfer.seed_norm]
    exact hphase
  obtain ⟨hW,hN⟩:=actual_global_phase_norm d A Wstar w hphi eta H0 he hP (fun i=>(x i:ℚ)) hx
  let W:=wOut d A w eta (fun i=>(x i:ℚ))
  let L:=lambdaPoly d A eta (fun i=>(x i:ℚ))
  have H:=actual_phase_scale d A R⁻¹ W Wstar L H0 hW hN
  refine ⟨triScale A (QuadraticAlgebra.C R⁻¹) (wPoly d A w eta (fun i=>(x i:ℚ))),
    QuadraticAlgebra.C R⁻¹*L,globalVec_repr d A R w eta x,?_⟩
  rw [scaledW_repr]
  exact H

#print axioms normalized_global_exact
end D5NormalizedPhase
