import RR1296D4B2ActualTargetIdealEntry
namespace RR1296D4B2ActualPrimeIdealProduct
open Polynomial RR1296D4B2ActualIdealIndex
open scoped BigOperators
variable (f : ℤ[X])
theorem sourceIdeal_contains_modulus (n : ℕ) (t : ℤ) : AdjoinRoot.of f (n:ℤ) ∈ sourceIdeal f n t := Ideal.subset_span (by simp)
theorem sourceIdeal_contains_root_difference (n : ℕ) (t : ℤ) : AdjoinRoot.root f-AdjoinRoot.of f t ∈ sourceIdeal f n t := Ideal.subset_span (by simp)
theorem sourceIdeals_coprime_moduli (n m : ℕ) (t s : ℤ) (h : IsCoprime (n:ℤ) (m:ℤ)) :
    IsCoprime (sourceIdeal f n t) (sourceIdeal f m s) := by
  obtain ⟨a,b,hab⟩ := h
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨AdjoinRoot.of f a * AdjoinRoot.of f (n:ℤ),?_,AdjoinRoot.of f b * AdjoinRoot.of f (m:ℤ),?_,?_⟩
  · exact (sourceIdeal f n t).mul_mem_left _ (sourceIdeal_contains_modulus f n t)
  · exact (sourceIdeal f m s).mul_mem_left _ (sourceIdeal_contains_modulus f m s)
  · simpa only [map_add,map_mul,map_one] using congrArg (AdjoinRoot.of f) hab
theorem sourceIdeals_coprime_same_prime (q : ℕ) [Fact q.Prime] (t s : ℤ) (h : (t:ZMod q)≠(s:ZMod q)) :
    IsCoprime (sourceIdeal f q t) (sourceIdeal f q s) := by
  have hU : IsUnit ((t-s:ℤ):ZMod q) := isUnit_iff_ne_zero.mpr (by rw [Int.cast_sub]; exact sub_ne_zero.mpr h)
  obtain ⟨a,b,hab⟩ := (ZMod.coe_int_isUnit_iff_isCoprime (t-s) q).mp hU
  let I := sourceIdeal f q t
  let J := sourceIdeal f q s
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  have hq : AdjoinRoot.of f (q:ℤ)∈I⊔J := Ideal.mem_sup_left (sourceIdeal_contains_modulus f q t)
  have ht : AdjoinRoot.root f-AdjoinRoot.of f t∈I⊔J := Ideal.mem_sup_left (sourceIdeal_contains_root_difference f q t)
  have hs : AdjoinRoot.root f-AdjoinRoot.of f s∈I⊔J := Ideal.mem_sup_right (sourceIdeal_contains_root_difference f q s)
  have hd : AdjoinRoot.of f (t-s)∈I⊔J := by
    convert (I⊔J).sub_mem hs ht using 1
    rw [map_sub]; ring
  have E := (I⊔J).add_mem ((I⊔J).mul_mem_left (AdjoinRoot.of f a) hq) ((I⊔J).mul_mem_left (AdjoinRoot.of f b) hd)
  have HE : AdjoinRoot.of f a*AdjoinRoot.of f (q:ℤ)+AdjoinRoot.of f b*AdjoinRoot.of f (t-s)=1 := by
    simpa only [map_add,map_mul,map_one] using congrArg (AdjoinRoot.of f) hab
  rw [HE] at E
  exact E
noncomputable def tenSourceIdeals (n q : ℕ) (t : ℤ) (s : Fin 9→ℤ) : Fin 10→Ideal (AdjoinRoot f) :=
  Fin.cases (sourceIdeal f n t) (fun i=>sourceIdeal f q (s i))
theorem actual_ten_ideals_pairwise (n q : ℕ) [Fact q.Prime] (t : ℤ) (s : Fin 9→ℤ)
    (h : IsCoprime (n:ℤ) (q:ℤ)) (hs : Function.Injective (fun i=>(s i:ZMod q))) :
    Pairwise (fun i j => IsCoprime (tenSourceIdeals f n q t s i) (tenSourceIdeals f n q t s j)) := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl|⟨i0,rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j0,rfl⟩
    · exact (hij rfl).elim
    · exact sourceIdeals_coprime_moduli f n q t (s j0) h
  · rcases Fin.eq_zero_or_eq_succ j with rfl|⟨j0,rfl⟩
    · exact (sourceIdeals_coprime_moduli f n q t (s i0) h).symm
    · exact sourceIdeals_coprime_same_prime f q (s i0) (s j0) (fun eq=>hij (congrArg Fin.succ (hs eq)))
theorem actual_ten_ideal_product_index (n q : ℕ) [Fact q.Prime] (hn : 0<n) (t : ℤ) (s : Fin 9→ℤ)
    (h : IsCoprime (n:ℤ) (q:ℤ)) (hs : Function.Injective (fun i=>(s i:ZMod q)))
    (ht : (n:ℤ)∣f.eval t) (hq : ∀ i, (q:ℤ)∣f.eval (s i)) :
    Nat.card (AdjoinRoot f ⧸ (sourceIdeal f n t * ∏ i : Fin 9, sourceIdeal f q (s i)))=n*q^9 := by
  let J := tenSourceIdeals f n q t s
  have hp : Pairwise (fun i j => IsCoprime (J i) (J j)) := actual_ten_ideals_pairwise f n q t s h hs
  have HE : (∏ i : Fin 10,J i) = ⨅ i : Fin 10,J i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s:=Finset.univ) (J:=J) (by intro i _ j _ hij; exact hp hij)
  have Hprod : (∏ i : Fin 10,J i)=sourceIdeal f n t*∏ i : Fin 9, sourceIdeal f q (s i) := by rw [Fin.prod_univ_succ]; rfl
  rw [←Hprod,HE,Nat.card_congr (Ideal.quotientInfRingEquivPiQuotient J hp).toEquiv,Nat.card_pi]
  rw [Fin.prod_univ_succ]
  change Nat.card (AdjoinRoot f ⧸ sourceIdeal f n t)*∏ i : Fin 9,Nat.card (AdjoinRoot f ⧸ sourceIdeal f q (s i))=n*q^9
  rw [actual_source_ideal_index f n hn t ht]
  simp_rw [actual_source_ideal_index f q (Fact.out : q.Prime).pos _ (hq _)]
  simp
#print axioms sourceIdeals_coprime_same_prime
#print axioms actual_ten_ideal_product_index
end RR1296D4B2ActualPrimeIdealProduct



