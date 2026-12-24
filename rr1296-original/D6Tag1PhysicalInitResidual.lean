import D6Tag1SameRawFourProduct
import D6Tag1ActualStartupNormJoin
import D6PhysicalCenteredH0
set_option linter.all false
set_option maxHeartbeats 530000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualBasisPort D6Tag1ActualBasis GammaActualFixedBasis GammaActualKxLane
open GammaActualIntegralFixedHandoff GammaActualActiveFloor GammaActualLowerTerminal D6PhysicalH0Exact
open GammaActualFixedOneReplay
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def initialPhysicalStage (d raw : Fin 364→A) (q b bU : A)
    (G : Fin 28→PT) (E : Fin 34→PT) : Stage A 7 28 34 :=
  ⟨actualH0 d (actual_u_from_lower d raw q b bU) q,G,E⟩
attribute [local irreducible] actual_u_from_lower actual_i_from_lower
attribute [local irreducible] D6Tag1ActualBasisPort.sourceBasisEval D6Tag1PhysicalVmat.sparseProject D6Tag1CenteredPhysical.kCenter
theorem initialStage_same_raw_residual (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q b bU bI : A) (P4 : FourLowerPorts A) (G : Fin 28→PT) (E : Fin 34→PT)
    (eu ei u i w : K)
    (hU : (value φ d (actual_u_from_lower d raw q b bU))^3=2+φ q*eu)
    (hI : (value φ d (actual_i_from_lower d raw q b bI))^2= -1+φ q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hG :
      let uu := value φ d (actual_u_from_lower d raw q b bU)
      let ii := value φ d (actual_i_from_lower d raw q b bI)
      let bank := realFourCoeffs d raw q P4 (actual_u_from_lower d raw q b bU) (actual_i_from_lower d raw q b bI)
      let aa := value φ d ∘ bank.aa
      let H := prodH D6PhysicalTag1.tag1 uu ii
      let N := normP D6Tag1G8.ab (fixedStart uu ii sourceBasis aa)
      pol φ d G=(actualCut N 34)/ₘ H)
    (hE :
      let uu := value φ d (actual_u_from_lower d raw q b bU)
      let ii := value φ d (actual_i_from_lower d raw q b bI)
      let bank := realFourCoeffs d raw q P4 (actual_u_from_lower d raw q b bU) (actual_i_from_lower d raw q b bI)
      let aa := value φ d ∘ bank.aa
      pol φ d E=∑ k∈Finset.range 6,C (((actualDV (hExpr D6PhysicalTag1.tag1) 6
        (actualTake (nExpr D6Tag1G8.ab sourceBasis aa) 34) 28 k).replay uu ii (φ q) eu ei).e)*X^k) :
    let bank := realFourCoeffs d raw q P4 (actual_u_from_lower d raw q b bU) (actual_i_from_lower d raw q b bI)
    let N := norm3 P (pol φ d bank.a) (pol φ d bank.b) (pol φ d bank.c)
    residual φ d q N (initialPhysicalStage d raw q b bU G E) := by
  let up := actual_u_from_lower d raw q b bU
  let ip := actual_i_from_lower d raw q b bI
  let bank := realFourCoeffs d raw q P4 up ip
  let uu := value φ d up
  let ii := value φ d ip
  let aa := value φ d ∘ bank.aa
  have h := D6Tag1ProductionStartup.actual_tag1_startup aa (φ q) uu ii eu ei u i w hU hI hu hi hw hw'
  dsimp only at hG hE h
  have hh : pol φ d (actualH0 d up q)=prodH D6PhysicalTag1.tag1 uu ii :=
    centered_H0_from_lower φ d raw hd q b bU bI
  have hn := actual_three_packs_norm φ d hd up ip bank.aa
  change norm3 P (pol φ d bank.a) (pol φ d bank.b) (pol φ d bank.c)=
    pol φ d (actualH0 d up q)*pol φ d G+C (φ q)*pol φ d E
  have hn' : norm3 P (pol φ d bank.a) (pol φ d bank.b) (pol φ d bank.c)=
      normP D6Tag1G8.ab (fixedStart uu ii sourceBasis aa) := hn
  rw [hn',hh,hG,hE]
  exact h.1
#print axioms initialStage_same_raw_residual
end D6Tag1ActualUpperPorts




