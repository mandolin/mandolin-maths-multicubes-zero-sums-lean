import D5PhaseVector
import D5PhaseReplay
namespace D5PhaseVectorReplay
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5ActualGuard D5PhaseVector
variable {K:Type*}[Field K]

def targetVec (A:K)(w:Tri A)(L:Q A):Fin 8→K:=
  ![(w 0).re,(w 1).re,(w 2).re,(w 0).im,(w 1).im,(w 2).im,L.re,L.im]

theorem targetVec_scale (A R:K)(w:Tri A)(L:Q A):
    targetVec A (triScale A (QuadraticAlgebra.C R) w) (QuadraticAlgebra.C R*L)=
    fun i=>R*targetVec A w L i:=by
  funext i
  fin_cases i <;> simp [targetVec,triScale,re_mul,im_mul,re_C,im_C]

theorem phaseVec_target (d A:K)(w:Tri A)(eta:Q A)(x:Fin 6→K):
    phaseVec d A w eta x=targetVec A (wPoly d A w eta x) (lambdaPoly d A eta x):=rfl

theorem actual_phaseVec_replay (d A:K)(wstar wloc:Six d A)
    (w v:Tri A)(hw:phi d A wstar=liftTri d A w)
    (hv:phi d A wloc=liftTri d A v)(eta L:Q A)(x:Fin 6→K)(R:K)
    (hx:IsUnit (mkSix d A x))
    (hW:wloc*star (mkSix d A x)=scalar d A L*wstar*mkSix d A x)
    (hL:star (eta*sixNorm d A (mkSix d A x))=QuadraticAlgebra.C R*L):
    phaseVec d A w eta x=fun i=>R*targetVec A v L i:=by
  obtain ⟨HL,HW⟩:=actual_local_phase_replay d A wstar wloc w hw eta L x R hx hW hL
  have HE:=congrArg (phi d A) HW
  rw [phi_input,input_coords,map_mul,phi_scalar,hv,←lift_scale] at HE
  have HT:=liftTri_inj d A _ _ HE
  rw [phaseVec_target,HL,HT,targetVec_scale]

#print axioms actual_phaseVec_replay
end D5PhaseVectorReplay
