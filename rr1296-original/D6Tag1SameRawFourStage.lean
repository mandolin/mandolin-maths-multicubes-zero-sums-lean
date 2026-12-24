import D6Tag1SamePointFibreOne
import D6Tag1SamePointFibreThree
import D6Tag1FrozenABC
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral D6Tag1PhysicalOrchestration
open D6Tag1ActualProjective D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6Tag1ActualCRT
open D6Tag1ActualBasisPort D6Tag1PhysicalVmat D6Tag1CenteredPhysical D6ActualVmat D6ActualProjectedTagOne
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
structure FourLowerPorts (A : Type*) where
  x : Fin 4→Port (Fin 364) A
  y : Fin 4→Port (Fin 364) A
  z : Fin 4→Port (Fin 364) A
  E : Fin 4→Port (Fin 364) A
def fourFinCases {β : Fin 4→Type*}
    (a : β 0) (b : β 1) (c : β 2) (e : β 3) (j : Fin 4) : β j :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases e (fun i=>Fin.elim0 i)))) j
noncomputable def stage0Fibre (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :=
  realFibre0 d raw q (P.x 0) (P.y 0) (P.z 0) (P.E 0)
noncomputable def stage1Fibre (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :=
  realFibre1 d raw q (P.x 1) (P.y 1) (P.z 1) (P.E 1)
noncomputable def stage2Fibre (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :=
  realFibre2 d raw q (P.x 2) (P.y 2) (P.z 2) (P.E 2)
noncomputable def stage3Fibre (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :=
  realFibre3 d raw q (P.x 3) (P.y 3) (P.z 3) (P.E 3)
noncomputable def fourStage (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (j : Fin 4) :
    RawFibre A (width j-1) :=
  fourFinCases (β:=fun j=>RawFibre A (width j-1)) (stage0Fibre d raw q P (fun _=>pConst 0)) (stage1Fibre d raw q P (fun _=>pConst 0))
    (stage2Fibre d raw q P (fun _=>pConst 0)) (stage3Fibre d raw q P (fun _=>pConst 0)) j
theorem width_pos_tag1 (j : Fin 4) : 0<width j := by fin_cases j <;> decide
noncomputable def fourStageD (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (j : Fin 4) :
    Fin (width j+1)→PT := fun i=>(fourStage d raw q P j).D
      (Fin.cast (by have := width_pos_tag1 j; omega) i)
noncomputable def fourStageZ (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (j : Fin 4) :
    Fin (width j)→PT := fun i=>(fourStage d raw q P j).z
      (Fin.cast (by have := width_pos_tag1 j; omega) i)
noncomputable def fourStageV (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) (j : Fin 4) :
    Fin (width j)→PT := fun i=>(fourStage d raw q P j).v
      (Fin.cast (by have := width_pos_tag1 j; omega) i)
theorem fourStageD_zero (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :
    fourStageD d raw q P 0=(stage0Fibre d raw q P (fun _=>pConst 0)).D := by
  funext i
  rfl
theorem fourStageZ_zero (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) :
    fourStageZ d raw q P 0=(stage0Fibre d raw q P (fun _=>pConst 0)).z := by
  funext i
  rfl
#print axioms fourStageZ_zero
structure FourLowerSession (φ : A→+*K) (d raw : Fin 364→A) (q : A) (P : FourLowerPorts A) : Prop where
  inverse : ∀j, d (iRead j)=raw (iRead j)*(zInput j (P.z j)).num+raw (iNext j)*q
  center : ∀j, d (cRead j)=raw (cRead j)+raw (cNext j)*q
  pointNorm : ∀j, value φ d (P.x j)^3+(if j=3 then 4 else 16)*value φ d (P.z j)^3-
    value φ d (P.y j)^2*value φ d (P.z j)=φ q*value φ d (P.E j)
  inv167 : d 167=raw 167*(projective d raw q 1 (P.x 1) (P.y 1) (P.z 1) (P.E 1)).2.1.num+raw 168*q
  inv169 : d 169=raw 169*(projective d raw q 2 (P.x 2) (P.y 2) (P.z 2) (P.E 2)).1.num+raw 170*q
  inv171 : d 171=raw 171*(pAdd d (projective d raw q 3 (P.x 3) (P.y 3) (P.z 3) (P.E 3)).2.1 (pConst 2)).num+raw 172*q
  inv173 : d 173=raw 173*(f3Value d raw q (projective d raw q 3 (P.x 3) (P.y 3) (P.z 3) (P.E 3)).2.1).num+raw 174*q
attribute [local irreducible] projective pol dt0 dt1 dt2 dt3
set_option maxHeartbeats 650000 in
theorem fourStage_regular_norm (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (P : FourLowerPorts A) (h : FourLowerSession φ d raw q P) (j : Fin 4) :
    (pol φ d (fourStageD d raw q P j)).Monic ∧
    (pol φ d (fourStageD d raw q P j)).natDegree=width j ∧
    ((pol φ d (fourStageZ d raw q P j))^3-GammaActualLowerTerminal.P)%ₘ(pol φ d (fourStageD d raw q P j))=
      C (φ q)*pol φ d (fourStageV d raw q P j) := by
  fin_cases j
  · exact realFibre0_norm φ d raw hd q _ _ _ _ _ (h.inverse 0) (h.center 0) (by simpa using h.pointNorm 0)
  · exact realFibre1_norm φ d raw hd q _ _ _ _ _ (h.inverse 1) (h.center 1) (by simpa using h.pointNorm 1) h.inv167
  · exact realFibre2_norm φ d raw hd q _ _ _ _ _ (h.inverse 2) (h.center 2) (by simpa using h.pointNorm 2) h.inv169
  · exact realFibre3_norm φ d raw hd q _ _ _ _ _ (h.inverse 3) (h.center 3) (by simpa using h.pointNorm 3) h.inv171 h.inv173
#print axioms fourStage_regular_norm

end D6Tag1ActualUpperPorts



