import CleanD6ActualCommonTower
import D6ActualSixScalarT
set_option linter.all false
set_option maxHeartbeats 1200000
namespace D6ActualJbase
open GammaActualRawAST.Cof137
variable {A : Type*} [CommRing A] [Nontrivial A]
theorem real_tower_ev (δ : Fin 4→A) (x : Fin 16→Six A) (c : A) (d : Nat) (p : Polynomial A) :
    evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ)
      (evWithPhysicalPower δ x c d (fun i=>p.coeff i.val)) =
      physicalEv (towerCoeff δ)
       (evalLanes (towerCoeff δ) (towerT δ) (towerU δ) (towerII δ) x) (towerCoeff δ c) d p :=
  evWithPhysicalPower_same_poly _ _ _ _ _ (towerT_square δ) (towerU_cube δ) (towerII_square δ) x c d p
#print axioms real_tower_ev
end D6ActualJbase
