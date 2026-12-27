import Lean
namespace RR1296D3CMonomialCore
def monomials (n : Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap fun b => (List.range (n - 2*b + 1)).map fun a => (a,b)
def infinityMonomials (n : Nat) : List (Nat × Nat) :=
  (monomials n).map fun (a,b) => (a + 23 - n,b)

theorem mem_monomials (n a b : Nat) :
    (a,b) ∈ monomials n ↔ b < 3 ∧ a < n - 2*b + 1 := by
  simp [monomials]
  constructor
  · rintro ⟨c,hc,d,hd,rfl,rfl⟩
    exact ⟨hc,hd⟩
  · rintro ⟨hb,ha⟩
    exact ⟨b,hb,a,ha,rfl,rfl⟩
theorem mem_weight (n a b : Nat) (hn : 4 ≤ n) :
    (a,b) ∈ monomials n ↔ b < 3 ∧ a + 2*b ≤ n := by
  rw [mem_monomials]
  omega
theorem monomial_count (n : Nat) (hn : 4 ≤ n) :
    (monomials n).length = 3*n-3 := by
  simp [monomials, List.range_succ]
  omega
theorem mem_infinity (n a b : Nat) (hn : 4 ≤ n) (hmax : n ≤ 23) :
    (a,b) ∈ infinityMonomials n ↔
      b < 3 ∧ 23-n ≤ a ∧ a+2*b ≤ 23 := by
  simp only [infinityMonomials,List.mem_map,Prod.exists]
  constructor
  · rintro ⟨c,d,hm,he⟩
    have h1 := (mem_weight n c d hn).mp hm
    simp only [Prod.mk.injEq] at he
    omega
  · intro h
    refine ⟨a+n-23,b,?_,?_⟩
    · apply (mem_weight n _ _ hn).mpr
      omega
    · simp
      omega
theorem finite_master (n a b : Nat) (hn : 4 ≤ n) (hmax : n ≤ 23)
    (h : (a,b) ∈ monomials n) : (a,b) ∈ monomials 23 := by
  rw [mem_weight n a b hn] at h
  rw [mem_weight 23 a b (by decide)]
  omega
theorem infinity_master (n a b : Nat) (hn : 4 ≤ n) (hmax : n ≤ 23)
    (h : (a,b) ∈ infinityMonomials n) : (a,b) ∈ monomials 23 := by
  rw [mem_infinity n a b hn hmax] at h
  rw [mem_weight 23 a b (by decide)]
  omega
theorem valid_index_monomial (n j : Nat) (hn : 4 ≤ n) (hj : j < 3*n-3) :
    let p := (monomials n).getD j (0,0)
    p.2 < 3 ∧ p.1+2*p.2 ≤ n := by
  have hj' : j < (monomials n).length := by rw [monomial_count n hn]; exact hj
  have hm : (monomials n).getD j (0,0) ∈ monomials n := by
    change ((monomials n)[j]?).getD (0,0) ∈ monomials n
    rw [List.getElem?_eq_getElem hj']
    exact List.getElem_mem hj'
  exact (mem_weight n _ _ hn).mp hm

theorem boundary_master_index (n j : Nat) (hn : 4 ≤ n) (hmax : n ≤ 23)
    (hj : j < 3*n-3) :
    let p := (monomials n).getD j (0,0)
    (p.1+23-n,p.2) ∈ monomials 23 := by
  have h := valid_index_monomial n j hn hj
  apply (mem_weight 23 _ _ (by decide)).mpr
  omega

#print axioms valid_index_monomial
#print axioms boundary_master_index
#print axioms mem_monomials
#print axioms mem_weight
#print axioms monomial_count
#print axioms mem_infinity
#print axioms finite_master
#print axioms infinity_master
end RR1296D3CMonomialCore
