import D6Tag1SameRawFourStage
set_option linter.all false
set_option maxHeartbeats 610000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6Tag1ActualProjective
open D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne GammaActualFixedBasis D6Tag1ActualBasis
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
structure RealFourCoeffs (A : Type*) where
  aa : Fin 24→Port (Fin 364) A
  u : (j:Fin 4)→Fin (width j)→Port (Fin 364) A
  a : Fin 12→Port (Fin 364) A
  b : Fin 10→Port (Fin 364) A
  c : Fin 8→Port (Fin 364) A
noncomputable def realFourCoeffs (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (u i : PT) : RealFourCoeffs A :=
  let basis := sourceBasisEval d u i
  let V := sparseProject d (physicalVmat d (fourStageD d raw q P) (fourStageZ d raw q P)) basis frozenKeep
  let M := projectedLeft V
  let F := projectedRight V
  let aa := viaCol (fun k=>(kCenter d raw q M F k).1)
  ⟨aa, (fun j k=>uLane d raw q M F (row j k)), A_pack d u i aa,B_pack d u i aa,C_pack d u i aa⟩
attribute [local irreducible] fourStageD fourStageZ fourStageV
theorem realFourCoeffs_product (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (P : FourLowerPorts A) (u i : PT) (h : FourLowerSession φ d raw q P)
    (h181 : d 181=raw 181+raw 182*q) (j : Fin 4) :
    let Cc := realFourCoeffs d raw q P u i
    let Z := pol φ d (fourStageZ d raw q P j)
    (pol φ d Cc.a+pol φ d Cc.b*Z+pol φ d Cc.c*Z^2)%ₘ(pol φ d (fourStageD d raw q P j))=
      C (φ q)*pol φ d (Cc.u j) :=
  frozen_actual_ABC_with_U φ d raw hd q _ _
    (fun j=>(fourStage_regular_norm φ d raw hd q P h j).1)
    (fun j=>(fourStage_regular_norm φ d raw hd q P h j).2.1)
    u i h181 j
#print axioms realFourCoeffs_product
end D6Tag1ActualUpperPorts

