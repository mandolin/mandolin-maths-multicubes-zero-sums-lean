import D6ActualFin16Eval
import D6ActualExtraSources
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {A B : Type*} [CommRing A] [CommRing B]
theorem six_map_prod (φ : A→+*B) (x y : Six A) :
    (oldMul x y).map φ = oldMul (x.map φ) (y.map φ) := by
  have h2 : φ (2:A)=(2:B) := by simpa only [one_add_one_eq_two,map_add,map_one] using (map_add φ (1:A) 1)
  ext <;> simp [oldMul,cub,Six.map,h2]
theorem six_map_scale (φ : A→+*B) (a : A) (x : Six A) :
    (x.scale a).map φ=(x.map φ).scale (φ a) := by
  ext <;> simp [Six.scale,Six.map]
theorem six_map_sum {ι : Type*} [Fintype ι] (φ : A→+*B) (x : ι→Six A) :
    (Six.sum x).map φ=Six.sum (fun i=>(x i).map φ) := by
  ext <;> simp [Six.sum,Six.map]
theorem actual_tensor_map (φ : A→+*B) (δ : Fin 4→A) (x y : Fin 16→Six A) (k : Fin 16) :
    (sixTensorMul (prodAt δ) x y k).map φ =
      sixTensorMul (prodAt (φ∘δ)) (fun i=>(x i).map φ) (fun i=>(y i).map φ) k := by
  unfold sixTensorMul
  rw [six_map_sum]
  congr 1
  funext ij
  split_ifs
  · rw [six_map_scale,six_map_prod]
    congr 1
    simp only [prodAt,map_prod,Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> simp
  · simp [Six.map,Six.zero]
theorem actual_kp_map (φ : A→+*B) (δ : Fin 4→A) (x : Fin 16→Six A) (n : Nat) (i : Fin 16) :
    (sixTensorKp (prodAt δ) x n i).map φ =
      sixTensorKp (prodAt (φ∘δ)) (fun j=>(x j).map φ) n i := by
  induction n generalizing i with
  | zero => simp only [sixTensorKp]; split_ifs <;> simp [Six.map,Six.zero]
  | succ n ih => simp only [sixTensorKp,actual_tensor_map,ih]
theorem actual_kp_in_target (φ : A→+*B) (δ : Fin 4→A) (t : Fin 4→B)
    (u ii : B) (h : ∀ i,t i^2=φ (δ i)) (hu : u^3=2) (hi : ii^2= -1)
    (x : Fin 16→Six A) (n : Nat) :
    productsEV (prodAt t) (fun i=>eval6 u ii ((sixTensorKp (prodAt δ) x n i).map φ)) =
      (productsEV (prodAt t) (fun i=>eval6 u ii ((x i).map φ)))^n := by
  simp only [actual_kp_map]
  exact physical_six_kp_comm_ring _ _ _ _ h hu hi _ _
#print axioms actual_tensor_map
#print axioms actual_kp_in_target
end D6ActualJbase



