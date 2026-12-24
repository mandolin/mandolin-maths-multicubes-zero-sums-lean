import D6Tag1UpperFromFold
set_option linter.all false
namespace D6Tag1PhysicalOrchestration
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6ActualMovingTwo D6PhysicalQuotient
open GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
def removeE (d : Fin 364→A) (D : Nat→PT) {n l m : Nat} (G : Fin l→PT)
    (err : Fin m→PT) (target inv : Fin n→PT) (e : PT) : Fin n→PT :=
  let v := addT d (mt d inv (addT d target (negT err))) (negT (sc e G))
  initialRemainder d n D (List.ofFn v)
def removeH (d : Fin 364→A) {h n : Nat} (H : Fin h→PT) (D : Fin (n+1)→PT) :=
  mt d H D
def removeErr (d : Fin 364→A) {h n m : Nat} (H : Fin h→PT) (err : Fin m→PT) (E : Fin n→PT) :=
  addT d err (mt d H E)
theorem actual_remove_E_tape (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    {n l m : Nat} (dT : Fin (n+1)→PT) (hm : (pol φ d dT).Monic) (hn : (pol φ d dT).natDegree=n)
    (G : Fin l→PT) (err : Fin m→PT) (target inv : Fin n→PT) (e : PT) :
    pol φ d (removeE d (padded (List.ofFn dT)) G err target inv e)=
       (pol φ d inv*(pol φ d target-pol φ d err)-pol φ d G*C (value φ d e))%ₘ(pol φ d dT) := by
  dsimp only [removeE,pol]
  rw [dv_tape φ d hd _ _ _ hm hn (D6PhysicalMovingInputs.value_padded_polyOf φ d dT)]
  change pol φ d (addT d (mt d inv (addT d target (negT err))) (negT (sc e G)))%ₘ(pol φ d dT)=_
  simp only [pol_add φ d hd,pol_mul φ d hd,pol_neg,pol_sc,sub_eq_add_neg]
  rw [mul_comm (C (value φ d e)) (pol φ d G)]
  rfl
set_option maxHeartbeats 520000 in
theorem actual_fold_one_physical (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) {n h l m : Nat} (dT : Fin (n+1)→PT)
    (hm : (pol φ d dT).Monic) (hn : (pol φ d dT).natDegree=n)
    (H : Fin h→PT) (G : Fin l→PT) (err : Fin m→PT) (target inv : Fin n→PT) (e : PT)
    (N : K[X])
    (hN : N=pol φ d H*pol φ d G+C (φ q)*pol φ d err)
    (hT : N%ₘ(pol φ d dT)=C (φ q)*pol φ d target)
    (hI : (pol φ d inv*pol φ d H)%ₘ(pol φ d dT)=
      (1+C (φ q)*C (value φ d e))%ₘ(pol φ d dT)) :
    let D := padded (List.ofFn dT)
    let E := removeE d D G err target inv e
    let GG := quotTape d (n:=n) D G
    let HH := removeH d H dT
    let ee := removeErr d H err E
    N=pol φ d HH*pol φ d GG+C (φ q)*pol φ d ee := by
  dsimp only [removeH,removeErr]
  rw [pol_mul φ d hd,pol_add φ d hd,pol_mul φ d hd,
    actual_remove_E_tape φ d hd dT hm hn]
  have HQ := quotTape_exact φ d hd (padded (List.ofFn dT)) G _ hm hn (D6PhysicalMovingInputs.value_padded_polyOf φ d dT)
  change pol φ d (quotTape d (n:=n) (padded (List.ofFn dT)) G)=pol φ d G/ₘ(pol φ d dT) at HQ
  rw [HQ]
  exact (actual_remove_fibre (pol φ d dT) (pol φ d H) (pol φ d G) N (pol φ d err)
    (pol φ d target) (pol φ d inv) (C (value φ d e)) hm (φ q) hN hT hI).2
#print axioms actual_fold_one_physical
end D6Tag1PhysicalOrchestration
