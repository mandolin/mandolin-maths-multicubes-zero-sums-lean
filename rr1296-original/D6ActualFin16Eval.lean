import D6FTensorFull
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {A : Type*} [CommRing A]
theorem physical_XOR_comm_ring (t δ : Fin 4→A) (U V : Fin 16→A) (h : ∀ i,t i^2=δ i) :
    productsEV (prodAt t) (tensorMul (prodAt δ) U V) =
     productsEV (prodAt t) U*productsEV (prodAt t) V := by
  rw [actual_XOR_eval]
  unfold overlapEV productsEV
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp : prodAt δ (andAt i j) = prodAt t (andAt i j)^2 := by
    simp only [prodAt,←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro k _
    split_ifs <;> simp [h]
  rw [hp,←prodAt_overlap]
  ring
theorem physical_six_XOR_comm_ring (t δ : Fin 4→A) (u ii : A)
    (h : ∀ i,t i^2=δ i) (hu : u^3=2) (hi : ii^2= -1) (U V : Fin 16→Six A) :
    productsEV (prodAt t) (fun i=>eval6 u ii (sixTensorMul (prodAt δ) U V i)) =
      productsEV (prodAt t) (fun i=>eval6 u ii (U i))*
      productsEV (prodAt t) (fun i=>eval6 u ii (V i)) := by
  simp only [exact_tensor_six_eval u ii hu hi]
  exact physical_XOR_comm_ring _ _ _ _ h
theorem physical_six_kp_comm_ring (t δ : Fin 4→A) (u ii : A)
    (h : ∀ i,t i^2=δ i) (hu : u^3=2) (hi : ii^2= -1) (K : Fin 16→Six A) (n : Nat) :
    productsEV (prodAt t) (fun i=>eval6 u ii (sixTensorKp (prodAt δ) K n i)) =
      (productsEV (prodAt t) (fun i=>eval6 u ii (K i)))^n := by
  induction n with
  | zero =>
    simp only [pow_zero,exact_tensorKp_eval u ii hu hi,tensorKp,productsEV,tensorOne,mul_ite,mul_zero,mul_one]
    rw [Finset.sum_eq_single 0]
    · simp [prodAt]
    · intro i _ e
      simp [e]
    · simp
  | succ n ih =>
    rw [pow_succ,←ih]
    exact physical_six_XOR_comm_ring _ _ _ _ h hu hi _ _
#print axioms physical_six_kp_comm_ring
end D6ActualJbase

