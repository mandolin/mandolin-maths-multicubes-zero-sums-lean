import D6Tag1FrozenABC
import D6ActualTag1Integrated
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral
open D6Tag1ActualBasisPort D6Tag1ActualBasis GammaActualFixedBasis GammaActualKxLane
open GammaIntegralJetRows GammaActualIntegralFixedHandoff GammaActualActiveFloor GammaActualLowerTerminal
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
theorem actual_three_packs_norm (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (u i : PT) (a : Fin 24→PT) :
    let c := fixedStart (value φ d u) (value φ d i) sourceBasis (value φ d ∘ a)
    norm3 P (pol φ d (A_pack d u i a)) (pol φ d (B_pack d u i a)) (pol φ d (C_pack d u i a))=
      normP D6Tag1G8.ab c := by
  let c := fixedStart (value φ d u) (value φ d i) sourceBasis (value φ d ∘ a)
  have hA : pol φ d (A_pack d u i a)=pack D6Tag1G8.ab c 0 := by
    simp [pol,polyOf,pack,D6Tag1G8.ab,A_pack,actual_startRead_value φ d hd,c,Fin.sum_univ_succ,Function.comp_def] <;> rfl
  have hB : pol φ d (B_pack d u i a)=pack D6Tag1G8.ab c 1 := by
    simp [pol,polyOf,pack,D6Tag1G8.ab,B_pack,actual_startRead_value φ d hd,c,Fin.sum_univ_succ,Function.comp_def] <;> rfl
  have hC : pol φ d (C_pack d u i a)=pack D6Tag1G8.ab c 2 := by
    simp [pol,polyOf,pack,D6Tag1G8.ab,C_pack,actual_startRead_value φ d hd,c,Fin.sum_univ_succ,Function.comp_def] <;> rfl
  dsimp only
  rw [hA,hB,hC]
  unfold normP norm3 GammaFixedActualG2.sourceNorm
  simp only [P,GammaFixedActualG2.sourceP,map_ofNat] <;> ring
#print axioms actual_three_packs_norm
end D6Tag1ActualUpperPorts



