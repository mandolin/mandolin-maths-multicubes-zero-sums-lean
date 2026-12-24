import D6Tag1ProjectionClosure
set_option linter.all false

namespace D6Tag1ProjectionClosure
open Polynomial Matrix D6LiteralTapes D6FormalActualPorts D6LiteralAdjMV D6PhysicalProjectionZ
open D6PhysicalActualELiteral D6PhysicalProjectionCenters GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def stageEZ (d raw : Fin 364→A) (q : A) (G : Fin 10→PT)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT) : Fin 9→PT :=
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (projectionR d a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := Z0Tape d raw bD rt a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  EZTape d q bD b c E0 Z0 de inv ei
set_option maxHeartbeats 520000 in
theorem actual_Z_EZ_identity (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h217 : d 217=raw 217+raw 218*q)
    (h228 : d 228=raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d raw q G)))
      (List.ofFn (projectionR d a b c))).1.num+raw 229*q)
    (h230 : d 230=raw 230+raw 231*q)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT)
    (hN : norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c)=
      pol φ d H*pol φ d G+C (φ q)*pol φ d err) :
    ((pol φ d (lateZ d raw q G a b c))^3-GammaActualLowerTerminal.P)%ₘ(pol φ d (D0Tape d raw q G))=
       C (φ q)*pol φ d (stageEZ d raw q G a b c H err) := by
  let D := pol φ d (D0Tape d raw q G)
  let bD := padded (List.ofFn (D0Tape d raw q G))
  let rt := List.ofFn (projectionR d a b c)
  let inv := projectInvTape d raw bD rt
  let ei := (physInv d 228 (actualSupportD d 8 bD rt).1 (raw 228) (raw 229)).2
  let Z0 := Z0Tape d raw bD rt a b c
  let de := fun k=>(centerZ d raw q k (Z0 k)).2
  let E0 := E0Tape d bD H G (zeta217Tape d raw q G) err (tau215 d raw G) (G 9)
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hI := actual_228_rem φ d raw hd q G a b c h228
  have hN0 := actual_N_to_E0 φ d raw hd q G h215 h217 H err _ hN
  have hZ := actual_Z_230_from_228 φ d raw hd q bD D hm hn hb h230 a b c
  have hZ0 := projection_Z0_remainder φ d raw hd bD D hm hn hb a b c
  change pol φ d (lateZ d raw q G a b c)=
     ((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD+
        C (φ q)*pol φ d de at hZ
  change pol φ d Z0=((GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b)*pol φ d inv)%ₘD at hZ0
  have hE := actual_EZ_tape φ d hd q bD D hm hn hb b c E0 Z0 de inv ei
  change ((pol φ d (lateZ d raw q G a b c))^3-GammaActualLowerTerminal.P)%ₘD=
       C (φ q)*pol φ d (EZTape d q bD b c E0 Z0 de inv ei)
  rw [hZ,hE,hZ0]
  rw [mul_comm (GammaActualLowerTerminal.P*(pol φ d c)^2-pol φ d a*pol φ d b) (pol φ d inv)]
  exact actual_project_Z D _ (pol φ d a) (pol φ d b) (pol φ d c) (pol φ d E0)
     (pol φ d inv) (C (value φ d ei)) (pol φ d de) hm (φ q) hN0 hI
#print axioms actual_Z_EZ_identity
end D6Tag1ProjectionClosure

