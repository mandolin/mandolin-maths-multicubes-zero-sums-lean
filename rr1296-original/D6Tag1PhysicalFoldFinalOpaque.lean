import D6Tag1PhysicalChartUpperClear
import D6Tag1IntegratedLowerResidue
set_option linter.all false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace D6Tag1ActualUpperPorts
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1InputBridge D6Tag1ProjectionClosure
open D6PhysicalActualELiteral D6LiteralAdjMV D6Tag1ActualCRT
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
attribute [local irreducible] lateDD lateY lateE bankPoly physicalSameChartUpper tag1Clear tag1Normal
def actual_tag1_fold_to_final_clear_opaque (φ : A→+*K) (hi : Function.Injective φ)
    (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q) (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
       (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q) (h241 : d 241=raw 241+raw 242*q)
    (h252 : d 252=raw 252+raw 253*q) (h274 : d 274=ctrEta raw+ctrXi raw*q)
    {l m : Nat} (HH : Fin l→PT) (err : Fin m→PT)
    (hN : GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d HH*pol φ d G+C (φ q)*pol φ d err) :=
  let D := lateDD d raw q G false
  let Y := lateY d raw q G false a b c
  let E := lateE d raw q G false a b c HH err
  let hY := actual_tag1_fold_lower_residue φ d raw hd q G a b c h215 h217 h228 h230 h241 h252 HH err hN
  actualTag1_upper_clear_same_chart φ hi d raw hd q D Y E (lateDD_physical_spec φ d raw q G).1
    (lateDD_physical_spec φ d raw q G).2 h274 hY
#print axioms lateDD_physical_spec
#print axioms actual_tag1_fold_to_final_clear_opaque
end D6Tag1ActualUpperPorts



