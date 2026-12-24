import D6Tag1PhysicalFourFoldFinalOpaque
import D6Tag1ActualFibre
set_option linter.all false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
namespace D6Tag1ActualUpperPorts
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1InputBridge D6Tag1ProjectionClosure D6PhysicalActualELiteral D6LiteralAdjMV
open D6Tag1ActualCRT D6Tag1PhysicalOrchestration GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
structure FibreInputSpecs (φ : A→+*K) (d raw : Fin 364→A) (q : A) (j : Fin 4)
    {n h : Nat} (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (H : Fin h→PT)
    (f : RawFibre A n) : Prop where
  monic : (pol φ d f.D).Monic
  degree : (pol φ d f.D).natDegree=n+1
  norm : ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v
  product : (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.u
  root : d (supportRead j)=raw (supportRead j)*
        (actualSupportD d n (padded (List.ofFn f.D)) (List.ofFn H)).1.num+raw (supportReadNext j)*q
theorem fibreInputSpecs_legal (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (j : Fin 4) {n h l m : Nat} (st : Stage A h l m)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (f : RawFibre A n)
    (hf : FibreInputSpecs φ d raw q j a b c st.H f) :
    legalStep φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c))
      st (materializeFibre d raw j a b c st.H f) :=
  actual_fibre_legal φ d raw hd q j st a b c f hf.monic hf.degree hf.norm hf.product hf.root
noncomputable def physicalFibreStep (d raw : Fin 364→A) (j : Fin 4)
    {n h l m : Nat} (st : Stage A h l m)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (f : RawFibre A n) :=
  useFibre d st (materializeFibre d raw j a b c st.H f)
attribute [local irreducible] pol lateDD lateY lateE physicalSameChartUpper tag1Clear tag1Normal
def actual_tag1_fold_materialized_to_clear (φ : A→+*K) (hi : Function.Injective φ)
    (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0) (q : A)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    {m : Nat} (st : Stage A 7 28 m) (f0 f1 : RawFibre A 2) (f2 f3 : RawFibre A 5)
    (hr : residual φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)) st)
    (h0 : FibreInputSpecs φ d raw q 0 a b c st.H f0)
    (h1 : let s := physicalFibreStep d raw 0 st a b c f0; FibreInputSpecs φ d raw q 1 a b c s.H f1)
    (h2 : let s := physicalFibreStep d raw 1 (physicalFibreStep d raw 0 st a b c f0) a b c f1;
        FibreInputSpecs φ d raw q 2 a b c s.H f2)
    (h3 : let s := physicalFibreStep d raw 2 (physicalFibreStep d raw 1 (physicalFibreStep d raw 0 st a b c f0) a b c f1) a b c f2;
        FibreInputSpecs φ d raw q 3 a b c s.H f3)
    (h215 : let G := (physicalFibreStep d raw 3 (physicalFibreStep d raw 2 (physicalFibreStep d raw 1 (physicalFibreStep d raw 0 st a b c f0) a b c f1) a b c f2) a b c f3).G;
        d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q)
    (h228 : let G := (physicalFibreStep d raw 3 (physicalFibreStep d raw 2 (physicalFibreStep d raw 1 (physicalFibreStep d raw 0 st a b c f0) a b c f1) a b c f2) a b c f3).G;
      d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G))) (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q) (h241 : d 241=raw 241+raw 242*q)
    (h252 : d 252=raw 252+raw 253*q) (h274 : d 274=ctrEta raw+ctrXi raw*q) :=
  let N := norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)
  let A0 := materializeFibre d raw 0 a b c st.H f0
  let S1 := useFibre d st A0
  let A1 := materializeFibre d raw 1 a b c S1.H f1
  let S2 := useFibre d S1 A1
  let A2 := materializeFibre d raw 2 a b c S2.H f2
  let S3 := useFibre d S2 A2
  let A3 := materializeFibre d raw 3 a b c S3.H f3
  actual_tag1_four_fold_to_final_clear φ hi d raw hd q a b c st A0 A1 A2 A3 N rfl hr
    (fibreInputSpecs_legal φ d raw hd q 0 st a b c f0 h0)
    (fibreInputSpecs_legal φ d raw hd q 1 S1 a b c f1 h1)
    (fibreInputSpecs_legal φ d raw hd q 2 S2 a b c f2 h2)
    (fibreInputSpecs_legal φ d raw hd q 3 S3 a b c f3 h3)
    h215 h217 h228 h230 h241 h252 h274
#print axioms actual_tag1_fold_materialized_to_clear
end D6Tag1ActualUpperPorts

