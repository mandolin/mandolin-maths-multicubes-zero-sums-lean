import D6PhysicalActualELiteral
set_option linter.all false

namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def lowerLeadInv (d raw : Fin 364→A) (x : PT) := physInv d 215 x (raw 215) (raw 216)
def lowerD0Center (d raw : Fin 364→A) (x : PT) (q : A) (k : Fin 9) :=
  physCenter d 217 x q (raw 217) (raw 218) (raw ⟨219+k.val,by omega⟩)
def lead215 (G : Fin 10→PT) := pMul (pConst 6) (G 9)
def h215Tape (d raw : Fin 364→A) (G : Fin 10→PT) :=
  pMul (lowerLeadInv d raw (lead215 G)).1 (G 9)
def tau215 (d raw : Fin 364→A) (G : Fin 10→PT) := (lowerLeadInv d raw (lead215 G)).2
def pair217 (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (k : Fin 9) :=
  let a:=pMul (pConst 6) (lowerLeadInv d raw (lead215 G)).1
  lowerD0Center d raw (pMul (G ⟨k.val,by omega⟩) a) q k
def D0Tape (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) :=
  monic9Tape (fun k=>(pair217 d raw q G k).1)
def zeta217Tape (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (k : Fin 10) : PT :=
  if h:k.val<9 then (pair217 d raw q G ⟨k.val,h⟩).2 else pNeg (tau215 d raw G)
theorem h215Tape_exact (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (h215 : d 215=raw 215*(lead215 G).num+raw 216*q) :
    6*value φ d (h215Tape d raw G)=1+φ q*value φ d (tau215 d raw G) := by
  have H := physical_session_inverse φ d hd 215 (lead215 G) q _ _ h215
  simp only [h215Tape,tau215,lowerLeadInv,lead215,value_mul,value_const,map_ofNat] at *
  linear_combination H
theorem D0Tape_spec (φ : A→+*K) (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) :
    let D:=D0Tape d raw q G
    (pol φ d D).Monic ∧ (pol φ d D).natDegree=9 ∧
      ∀k,value φ d (padded (List.ofFn D) k)=(pol φ d D).coeff k := by
  let a:=fun k=>(pair217 d raw q G k).1
  exact ⟨(monic9Tape_spec φ d a).1,(monic9Tape_spec φ d a).2,
    D6PhysicalMovingInputs.value_padded_polyOf φ d (monic9Tape a)⟩
#print axioms h215Tape_exact
#print axioms D0Tape_spec
end D6PhysicalActualELiteral


namespace D6PhysicalActualELiteral
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalComp36 D6PhysicalProjectionCenters
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def phasePort (negate : Bool) : PT := pConst (intPhase negate:A)
noncomputable def lateZ (d raw : Fin 364→A) (q : A) (G : Fin 10→PT)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (k : Fin 9) : PT :=
  let D := padded (List.ofFn (D0Tape d raw q G))
  let R := List.ofFn (projectionR d a b c)
  (D6PhysicalProjectionZ.ZTape d raw q D R a b c k).1
def lateDf (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (negate : Bool) : Fin 10→PT :=
  monic9Tape (rescaleD d (phasePort negate) (h215Tape d raw G) (D0Tape d raw q G))
def lateDD (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (negate : Bool) : Fin 10→PT :=
  monic9Tape (fun k=>(centerD d raw q k
    (rescaleD d (phasePort negate) (h215Tape d raw G) (D0Tape d raw q G) k)).1)
noncomputable def lateY (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (negate : Bool)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (k : Fin 9) : PT :=
  (centerY d raw q k
    (rescaleZ d (phasePort negate) (h215Tape d raw G) (lateZ d raw q G a b c) k)).1
noncomputable def lateE (d raw : Fin 364→A) (q : A) (G : Fin 10→PT) (negate : Bool)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT) : Fin 9→PT :=
  let t := tau215 d raw G
  EcompleteTape d raw q
    (padded (List.ofFn (D0Tape d raw q G))) (padded (List.ofFn (lateDf d raw q G negate)))
    (padded (List.ofFn (lateDD d raw q G negate))) (D0Tape d raw q G)
    a b c H G (zeta217Tape d raw q G) err t (G 9) (phasePort negate) (h215Tape d raw G)
    (jTape d q t 18) (jTape d q t 5) (peTape negate)
theorem late_divisor_specs (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (G : Fin 10→PT) (negate : Bool) :
    ∀ D ∈ [D0Tape d raw q G,lateDf d raw q G negate,lateDD d raw q G negate],
      (pol φ d D).Monic ∧ (pol φ d D).natDegree=9 ∧
      ∀k,value φ d (padded (List.ofFn D) k)=(pol φ d D).coeff k := by
  intro D hD
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl|rfl|rfl
  · exact D0Tape_spec φ d raw q G
  · exact ⟨(monic9Tape_spec φ d _).1,(monic9Tape_spec φ d _).2,
      D6PhysicalMovingInputs.value_padded_polyOf φ d _⟩
  · exact ⟨(monic9Tape_spec φ d _).1,(monic9Tape_spec φ d _).2,
      D6PhysicalMovingInputs.value_padded_polyOf φ d _⟩
#print axioms late_divisor_specs
end D6PhysicalActualELiteral


