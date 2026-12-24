import D6Tag1ScaledYE
import D6FLowerUpperAssembly
set_option linter.all false
namespace D6Tag1ProjectionClosure
open Polynomial AdjoinRoot D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV D6PhysicalActualELiteral
open GammaActualUpperJoined GammaActualUpperFinalChain GammaActualUpperCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
set_option maxHeartbeats 650000 in
theorem actual_Tag1_upper_from_fold (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (negate : Bool) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q) (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q) (h241 : d 241=raw 241+raw 242*q) (h252 : d 252=raw 252+raw 253*q)
    {l m : Nat} (HH : Fin l→PT) (err : Fin m→PT)
    (hN : GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d HH*pol φ d G+C (φ q)*pol φ d err)
    (g W p tail : K[X]) (sg : K) (wt : Nat)
    (hf : (g^3-GammaActualUpperPE.Pe (intPhase negate:K)).Monic)
    (hfd : (g^3-GammaActualUpperPE.Pe (intPhase negate:K)).natDegree=33)
    (hv0 : (p-p%ₘ(pol φ d (lateDD d raw q G negate))+C (φ q)*tail).natDegree<33)
    (hG : mk (pol φ d (lateDD d raw q G negate)) g=
      mk (pol φ d (lateDD d raw q G negate)) (pol φ d (lateY d raw q G negate a b c))+
        of (pol φ d (lateDD d raw q G negate)) (φ q)*mk (pol φ d (lateDD d raw q G negate)) W)
    (hs : sg*sg=1)
    (u : Fin ((g^3-GammaActualUpperPE.Pe (intPhase negate:K)).natDegree)→K) :
    let eps : K := intPhase negate
    let D := pol φ d (lateDD d raw q G negate)
    let Y := pol φ d (lateY d raw q G negate a b c)
    let E := pol φ d (lateE d raw q G negate a b c HH err)
    let f := g^3-GammaActualUpperPE.Pe eps
    let v0 := p-p%ₘD+C (φ q)*tail
    let e0 := tail%ₘD
    let Ef := (E+cubeHigh Y W (C (φ q)))%ₘD
    let α := (mk f v0)^wt
    let B := ((φ q)^9*sg)^wt
    let n := (sg*slotDet D f Ef v0 e0)^wt
    let x := mk f (C eps+C 18*X)
    let Gu := mk f g
    let H := obs f hf α u 1
    let S := obs f hf α u x
    let Wg := obs f hf α u Gu
    let K3 := powerdiff f hf α u Gu 2
    let K6 := powerdiff f hf α u x 5
    4*(3*H*Wg)^3-S^6+H^6=n*((108*H^3*K3-K6)*B) := by
  let D := pol φ d (lateDD d raw q G negate)
  let Y := pol φ d (lateY d raw q G negate a b c)
  let E := pol φ d (lateE d raw q G negate a b c HH err)
  have hZ := actual_Z_EZ_identity φ d raw hd q G a b c h215 h217 h228 h230 HH err hN
  have hY : (Y^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘD=C (φ q)*E := by
    rw [←GammaActualLowerUpperAssembly.actual_Pe_eq]
    exact actual_scaled_Y_E_identity φ d raw hd q G negate a b c h215 h241 h252 HH err hZ
  have hD := late_divisor_specs φ d raw q G negate (lateDD d raw q G negate) (by simp)
  have he : (intPhase negate:K)^6=1 := by cases negate <;> norm_num [intPhase]
  have I := actual_upper_from_lower_portal (ι:=Fin 1) g (intPhase negate:K) he
    (fun _=>D) (fun _=>Y) (fun _=>E) (fun _=>W) (fun _=>p) (fun _=>tail)
    (fun _=>φ q) (fun _=>sg) (fun _=>wt) (fun _=>hD.1) (fun _=>hD.2.1) hf hfd
    (fun _=>hv0) (fun _=>hY) (fun _=>hG) (fun _=>hs) u
  dsimp only at I ⊢
  simpa only [Fin.prod_univ_one,D,Y,E] using I
#print axioms actual_Tag1_upper_from_fold
end D6Tag1ProjectionClosure

