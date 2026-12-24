import D6ActualFin16Eval
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137.Tensor
variable {A : Type*} [CommRing A]
def mark (j : Fin 4) : Fin 16 := Fin.ofNat 16 (2^j.val)
theorem mark_xor_equiv : ∀ (j : Fin 4) (k l : Fin 16), xorAt (mark j) l=k ↔ l=xorAt k (mark j) := by decide
theorem mark_and_overlap : ∀ (j : Fin 4) (k : Fin 16), andAt (mark j) (xorAt k (mark j))=
    (if k.val.testBit j.val then 0 else mark j) := by decide
def scalarTLanes (δ : Fin 4→A) (j : Fin 4) (U : Fin 16→A) (k : Fin 16) : A :=
  (if k.val.testBit j.val then 1 else δ j)*U (xorAt k (mark j))
theorem prodAt_mark (δ : Fin 4→A) (j : Fin 4) : prodAt δ (mark j)=δ j := by
  fin_cases j <;> simp [prodAt,mark,Fin.prod_univ_succ,Nat.testBit,Nat.shiftRight_eq_div_pow]
theorem physical_scalar_t_lanes (δ : Fin 4→A) (j : Fin 4) (U : Fin 16→A) (k : Fin 16) :
    tensorMul (prodAt δ) (fun i=>if i=mark j then 1 else 0) U k = scalarTLanes δ j U k := by
  unfold tensorMul scalarTLanes
  rw [Finset.sum_eq_single (mark j)]
  · simp only [if_pos rfl,mul_one,mark_xor_equiv]
    rw [Finset.sum_eq_single (xorAt k (mark j))]
    · rw [if_pos rfl,mark_and_overlap]
      by_cases h : k.val.testBit j.val
      · simp [h,prodAt]
      · simp [h,prodAt_mark]
    · intro l _ hl
      simp [hl]
    · simp
  · intro l _ hl
    simp [hl]
  · simp
theorem physical_scalar_t_eval (δ t : Fin 4→A) (h : ∀ j,t j^2=δ j)
    (j : Fin 4) (U : Fin 16→A) :
    productsEV (prodAt t) (scalarTLanes δ j U) = t j*productsEV (prodAt t) U := by
  have he : scalarTLanes δ j U = tensorMul (prodAt δ) (fun i=>if i=mark j then 1 else 0) U := by
    funext k
    exact (physical_scalar_t_lanes δ j U k).symm
  rw [he,physical_XOR_comm_ring _ _ _ _ h]
  congr 1
  unfold productsEV
  rw [Finset.sum_eq_single (mark j)]
  · simp [prodAt_mark]
  · intro l _ hl
    simp [hl]
  · simp
#print axioms physical_scalar_t_lanes
#print axioms physical_scalar_t_eval
end D6ActualJbase


