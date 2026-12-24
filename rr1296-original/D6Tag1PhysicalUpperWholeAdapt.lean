import D6Tag1LiteralRawK
import D6Tag1LiteralZE
import D6Tag1ActualSlotN
set_option linter.all false
set_option maxHeartbeats 650000
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
structure PhysicalUpper (A : Type*) where
  N : Port (Fin 364) A
  H : Port (Fin 364) A
  S : Port (Fin 364) A
  Z : Port (Fin 364) A
  E : Port (Fin 364) A
noncomputable def physicalUpperTape (d raw : Fin 364→A) (q : PT)
    (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT) {n : Nat} (hn : n=33) : PhysicalUpper A :=
  let M := tag1MAdapt d D f Ef α e n hn
  let p : Fin n→PT := fun i=>phiBank raw (Fin.cast hn i)
  let o := literalHsw d raw hn M g
  let K3 := literalRawK d f hn M p g 2
  let K6 := literalRawK d f hn M p sourceXBank 5
  ⟨physicalSlotN d D f Ef α e, o.1, o.2.1, literalZ o.1 o.2.2, literalE d o.1 K3 K6 q⟩
theorem physicalUpperTape_read (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : PT) (D : Fin 10→PT) (f : Fin 34→PT) (Ef : Fin 9→PT)
    (α : Fin 33→PT) (e : Fin 9→PT) (g : Fin 12→PT)
    (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
    (hf : (bankPoly φ d f).Monic) (hn : (bankPoly φ d f).natDegree=33) :
    let F := bankPoly φ d f
    let v := mk F (bankPoly φ d α)
    let p := fun i : Fin F.natDegree=>value φ d (phiBank raw (Fin.cast hn i))
    let X0 := mk F (1+C 18*X)
    let G := mk F (bankPoly φ d g)
    let H := obs F hf v p 1
    let S := obs F hf v p X0
    let W := obs F hf v p G
    let K3 := powerdiff F hf v p G 2
    let K6 := powerdiff F hf v p X0 5
    let o := physicalUpperTape d raw q D f Ef α e g hn
    value φ d o.N=GammaActualUpperFinalChain.slotDet (bankPoly φ d D) F (bankPoly φ d Ef) (bankPoly φ d α) (bankPoly φ d e)
    ∧ value φ d o.H=H ∧ value φ d o.S=S ∧ value φ d o.Z=3*H*W ∧
      value φ d o.E=(108*H^3*K3-K6)*value φ d q^9 := by
  dsimp only
  let F := bankPoly φ d f
  let v := mk F (bankPoly φ d α)
  let p := fun i : Fin F.natDegree=>phiBank raw (Fin.cast hn i)
  let M := tag1MAdapt d D f Ef α e _ hn
  have hM := actualM_alphaMatrix φ d hd D f Ef α e hD hD9 hf hn
  have hh := literalHsw_reads φ d raw hd F hf hn v M g hM
  have hk3 := literalRawK_value φ d hd D Ef e hD hD9 f hf hn v M p hM g (by decide : 11<33) 2
  have hk6 := literalRawK_value φ d hd D Ef e hD hD9 f hf hn v M p hM sourceXBank (by decide : 1<33) 5
  rw [sourceXPoly] at hk6
  have nh := physical_slotN_read φ d hd D f Ef α e hD hD9 hf hn
  refine ⟨nh,?_,?_,?_,?_⟩
  · exact hh.1
  · exact hh.2.1
  · rw [physicalUpperTape,literalZ_value]
    exact congrArg₂ (fun x y : K=>3*x*y) hh.1 hh.2.2
  · rw [physicalUpperTape,literalE_value φ d hd]
    exact congrArg₂ (fun xy z : K=> (xy-z)*value φ d q^9)
      (congrArg₂ (fun x y : K=>108*x^3*y) hh.1 hk3) hk6
#print axioms physicalUpperTape_read
end D6Tag1ActualUpperPorts



