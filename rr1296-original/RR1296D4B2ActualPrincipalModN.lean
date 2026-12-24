import RR1296D4B2ActualPrimeIdealProduct
namespace RR1296D4B2ActualPrincipalModN
open Polynomial RR1296D4B2ActualIdealIndex RR1296D4B2ActualPrimeIdealProduct
open scoped BigOperators
variable (f : ℤ[X])
theorem sourceIdeal_modulus_coprime (n q : ℕ) (s : ℤ) (hc : IsCoprime (n:ℤ) (q:ℤ)) :
    IsCoprime (sourceIdeal f q s) (Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))) := by
  obtain ⟨u,v,huv⟩ := hc
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨AdjoinRoot.of f v*AdjoinRoot.of f (q:ℤ),?_,AdjoinRoot.of f u*AdjoinRoot.of f (n:ℤ),?_,?_⟩
  · exact (sourceIdeal f q s).mul_mem_left _ (sourceIdeal_contains_modulus f q s)
  · exact (Ideal.span _).mul_mem_left _ (Ideal.mem_span_singleton_self _)
  · have H := congrArg (AdjoinRoot.of f) huv
    simp only [map_add,map_mul,map_one] at H
    linear_combination H
theorem actual_principal_sum_mod_n (n q : ℕ) (t : ℤ) (s : Fin 9→ℤ) (hc : IsCoprime (n:ℤ) (q:ℤ))
    (a : AdjoinRoot f) (hp : sourceIdeal f n t*∏ i : Fin 9,sourceIdeal f q (s i)=Ideal.span ({a}:Set (AdjoinRoot f))) :
    Ideal.span ({a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t := by
  let N := Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))
  let J := ∏ i : Fin 9,sourceIdeal f q (s i)
  have hNJ : IsCoprime J N := IsCoprime.prod_left (by intro i _; exact sourceIdeal_modulus_coprime f n q (s i) hc)
  have hN : N≤sourceIdeal f n t := Ideal.span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact sourceIdeal_contains_modulus f n t)
  rw [←hp]
  change sourceIdeal f n t*J⊔N=sourceIdeal f n t
  rw [mul_comm,Ideal.mul_sup_eq_of_coprime_left hNJ.sup_eq,sup_eq_left.mpr hN]
#print axioms actual_principal_sum_mod_n
end RR1296D4B2ActualPrincipalModN
