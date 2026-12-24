import RR1296D4B2ActualStartKernelGeometry
import RR1296D4B2ActualNeutralNormModq
namespace RR1296D4B2ActualFieldBasisRead
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6Tag1ActualBasisPort AtlasD6UniversalStart AtlasD6UniversalBank GammaActualFixedBasis D6Tag1ActualBasis
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
open GammaActualKxLane D6Tag1CenteredPhysical
lemma sourceUS_value_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(u i:Port (Fin 364) ℤ)(k:Fin 6):
 D6FormalActualPorts.value φ d (sourceUS u i k)=
 GammaActualKxLane.mon (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) k:=by
 fin_cases k <;> (simp [sourceUS,value_const,value_mul,GammaActualKxLane.mon,pow_succ] <;> ring)
lemma startCoeff_value_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)
 (a:Fin 24→Port (Fin 364) ℤ)(r:Fin 30)(k:Fin 6):
 D6FormalActualPorts.value φ d (startCoeff d a r k)=
 fixedCoeffs (sourceBasis (K:=K)) (fun c=>D6FormalActualPorts.value φ d (a c)) r k:=by
 rw [startCoeff,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedCoeffs sourceBasis
 apply Finset.sum_congr rfl
 intro c _
 by_cases hc:D6Tag1ActualBasis.B r c k=0 <;> simp [hc,value_const,value_mul,liftSix]
lemma actual_startRead_value_field {K:Type*}[Field K](φ:ℤ→+*K)(d:Fin 364→ℤ)(hd:∀i,φ (d i)≠0)
 (u i:Port (Fin 364) ℤ)(a:Fin 24→Port (Fin 364) ℤ)(r:Fin 30):
 D6FormalActualPorts.value φ d (startRead d u i a r)=
 fixedStart (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) sourceBasis
 (fun c=>D6FormalActualPorts.value φ d (a c)) r:=by
 rw [startRead,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 unfold fixedStart GammaActualKxLane.value
 apply Finset.sum_congr rfl
 intro k _
 by_cases hk:∃c:Fin 24,D6Tag1ActualBasis.B r c k≠0
 · simp [coefLive,hk,value_mul,startCoeff_value_field φ d hd,sourceUS_value_field]
 · have hb:∀c:Fin 24,D6Tag1ActualBasis.B r c k=0:=by simpa using hk
   simp [coefLive,hk,value_const,fixedCoeffs,sourceBasis,liftSix,hb]

#print axioms actual_startRead_value_field
end RR1296D4B2ActualFieldBasisRead

