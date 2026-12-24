import D6Tag1ProjectedCenterU
import D6ActualTag1Integrated
set_option linter.all false
namespace D6Tag1ActualBasisPort
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6Tag1CenteredPhysical
open GammaActualFixedBasis GammaActualKxLane
open D6Tag1ActualBasis
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def sixEvalPort (d : Fin 364→A) (u i : PT) (r : Fin 6→Int) : PT :=
  (List.ofFn fun k : Fin 6 =>
    if r k=0 then pConst 0 else pMul (pMul (pConst (r k:A)) (pPow u (k.val%3))) (pPow i (k.val/3)))
    |>.foldl (pAdd d) (pConst 0)
theorem sixEval_value (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) (r : Fin 6→Int) :
    D6FormalActualPorts.value φ d (sixEvalPort d u i r)=
      GammaActualKxLane.value (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) (liftSix r) := by
  rw [sixEvalPort,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
  unfold GammaActualKxLane.value
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk:r k=0
  · simp [hk,liftSix,value_const]
  · simp [hk,liftSix,value_const,value_mul,value_pow,GammaActualKxLane.mon,mul_assoc]
def basisPort (d : Fin 364→A) (u i : PT) : Matrix (Fin 30) (Fin 24) PT :=
    fun r c=>sixEvalPort d u i (D6Tag1ActualBasis.B r c)
def frozenKeep (r : Fin 30) (c : Fin 24) : Bool := decide (r ∈ colSupport c)
theorem frozenKeep_basis_zero (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) (r : Fin 30) (c : Fin 24) (hk : frozenKeep r c=false) :
    D6FormalActualPorts.value φ d (basisPort d u i r c)=0 := by
  have hz : r ∉ colSupport c := by simpa [frozenKeep] using hk
  unfold basisPort
  rw [B_zero_outside r c hz,sixEval_value φ d hd]
  simp [GammaActualKxLane.value,liftSix]
theorem matrix_frozen_true (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) :
    (basisPort d u i).map (D6FormalActualPorts.value φ d)=
      fixedEval (D6FormalActualPorts.value φ d u) (D6FormalActualPorts.value φ d i) sourceBasis := by
  ext r c
  exact sixEval_value φ d hd u i _
#print axioms frozenKeep_basis_zero
#print axioms matrix_frozen_true
end D6Tag1ActualBasisPort
