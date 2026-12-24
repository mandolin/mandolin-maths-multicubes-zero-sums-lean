import D6ActualFin16Map
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {A B : Type*} [CommRing A] [CommRing B]
def evalLanes (φ : A→+*B) (t : Fin 4→B) (u ii : B) (U : Fin 16→Six A) : B :=
    productsEV (prodAt t) (fun i=>eval6 u ii ((U i).map φ))
def evWithPhysicalPower (δ : Fin 4→A) (x : Fin 16→Six A) (c : A) (d : Nat)
    (co : Fin (d+1)→A) (j : Fin 16) : Six A :=
  Six.sum fun i : Fin (d+1) => (sixTensorKp (prodAt δ) x i.val j).scale (co i*c^(d-i.val))
theorem evWithPhysicalPower_eval (φ : A→+*B) (δ : Fin 4→A) (t : Fin 4→B)
    (u ii : B) (h : ∀ i,t i^2=φ (δ i)) (hu : u^3=2) (hi : ii^2= -1)
    (x : Fin 16→Six A) (c : A) (d : Nat) (co : Fin (d+1)→A) :
    evalLanes φ t u ii (evWithPhysicalPower δ x c d co) =
      ∑ i : Fin (d+1), φ (co i) * (evalLanes φ t u ii x)^i.val * (φ c)^(d-i.val) := by
  unfold evalLanes at *
  simp only [evWithPhysicalPower,six_map_sum,eval6_sum,six_map_scale,eval6_scale,map_mul,map_pow]
  unfold productsEV
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e := actual_kp_in_target φ δ t u ii h hu hi x i.val
  unfold productsEV at e
  rw [←e,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem evWithPhysicalPower_same_poly (φ : A→+*B) (δ : Fin 4→A) (t : Fin 4→B)
    (u ii : B) (h : ∀ i,t i^2=φ (δ i)) (hu : u^3=2) (hi : ii^2= -1)
    (x : Fin 16→Six A) (c : A) (d : Nat) (p : A[X]) :
    evalLanes φ t u ii (evWithPhysicalPower δ x c d (fun i=>p.coeff i.val)) =
      physicalEv φ (evalLanes φ t u ii x) (φ c) d p := by
  rw [evWithPhysicalPower_eval φ δ t u ii h hu hi,physicalEv_terms,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Fin.sum_univ_eq_sum_range (fun k=>φ (p.coeff k)*(evalLanes φ t u ii x)^k*(φ c)^(d-k)) (d+1)
#print axioms evWithPhysicalPower_same_poly
end D6ActualJbase


