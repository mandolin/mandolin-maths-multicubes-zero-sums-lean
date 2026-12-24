import D6Tag1PhysicalFoldFinalOpaque
import D6Tag1PhysicalFourFold
set_option linter.all false
set_option maxHeartbeats 1100000
namespace D6Tag1ActualUpperPorts
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1InputBridge D6Tag1ProjectionClosure D6PhysicalActualELiteral D6LiteralAdjMV
open D6Tag1ActualCRT D6Tag1PhysicalOrchestration
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
attribute [local irreducible] foldTag1 pol lateDD lateY lateE physicalSameChartUpper tag1Clear tag1Normal
def actual_tag1_four_fold_to_final_clear (φ : A→+*K) (hi : Function.Injective φ)
    (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    {m : Nat} (st : Stage A 7 28 m) (f0 f1 : Fibre A 3) (f2 f3 : Fibre A 6)
    (N : K[X]) (hN : N=GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c))
    (hr : residual φ d q N st)
    (h0 : legalStep φ d q N st f0)
    (h1 : legalStep φ d q N (useFibre d st f0) f1)
    (h2 : legalStep φ d q N (useFibre d (useFibre d st f0) f1) f2)
    (h3 : legalStep φ d q N (useFibre d (useFibre d (useFibre d st f0) f1) f2) f3)
    (h215 : let G := (foldTag1 d st f0 f1 f2 f3).G; d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q)
    (h228 : let G := (foldTag1 d st f0 f1 f2 f3).G; d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
       (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q) (h241 : d 241=raw 241+raw 242*q)
    (h252 : d 252=raw 252+raw 253*q) (h274 : d 274=ctrEta raw+ctrXi raw*q) :=
  let s := foldTag1 d st f0 f1 f2 f3
  let hres := foldTag1_physical_residual φ d hd q N st f0 f1 f2 f3 hr h0 h1 h2 h3
  actual_tag1_fold_to_final_clear_opaque φ hi d raw hd q s.G a b c h215 h217 h228 h230 h241 h252 h274 s.H s.err (hN.symm.trans hres)
#print axioms actual_tag1_four_fold_to_final_clear
end D6Tag1ActualUpperPorts
