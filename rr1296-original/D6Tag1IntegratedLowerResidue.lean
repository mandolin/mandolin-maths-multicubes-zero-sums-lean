import D6Tag1ActualFSource
import D6Tag1UpperFromFold
set_option linter.all false
set_option maxHeartbeats 500000
namespace D6Tag1ActualUpperPorts
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1InputBridge D6Tag1ProjectionClosure
open D6PhysicalActualELiteral D6LiteralAdjMV D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem lateDD_physical_spec (φ : A→+*K) (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) :
    (bankPoly φ d (lateDD d raw q G false)).Monic ∧
    (bankPoly φ d (lateDD d raw q G false)).natDegree=9 := by
  unfold lateDD
  exact monic9Tape_spec φ d _
theorem actual_tag1_fold_lower_residue (φ : A→+*K) 
    (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q) (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
       (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q) (h241 : d 241=raw 241+raw 242*q)
    (h252 : d 252=raw 252+raw 253*q)
    {l m : Nat} (HH : Fin l→PT) (err : Fin m→PT)
    (hN : GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d HH*pol φ d G+C (φ q)*pol φ d err) :
    let D := lateDD d raw q G false
    let Y := lateY d raw q G false a b c
    let E := lateE d raw q G false a b c HH err
    ((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (1:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E := by
  let D := lateDD d raw q G false
  let Y := lateY d raw q G false a b c
  let E := lateE d raw q G false a b c HH err
  change ((pol φ d Y)^3-GammaActualUpperPE.Pe (1:K))%ₘ(pol φ d D)=C (φ q)*pol φ d E
  have hZ := actual_Z_EZ_identity φ d raw hd q G a b c h215 h217 h228 h230 HH err hN
  have hY := actual_scaled_Y_E_identity φ d raw hd q G false a b c h215 h241 h252 HH err hZ
  have hp : GammaActualLowerTerminal.Pe (D6PhysicalActualELiteral.intPhase false:K)=GammaActualUpperPE.Pe (1:K) := by
    norm_num [intPhase,GammaActualLowerUpperAssembly.actual_Pe_eq]
  rw [hp] at hY
  exact hY
#print axioms actual_tag1_fold_lower_residue
end D6Tag1ActualUpperPorts

