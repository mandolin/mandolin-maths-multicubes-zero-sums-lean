import Lean

namespace RR1296D2

def pivotCol (m : Nat) (i : Fin m) : Fin (m+6) := ⟨i.val, by omega⟩
def freeCol (m : Nat) (i : Fin 6) : Fin (m+6) := ⟨m+i.val, by omega⟩

@[simp] theorem pivotCol_val (m : Nat) (i : Fin m) : (pivotCol m i).val = i.val := rfl
@[simp] theorem freeCol_val (m : Nat) (i : Fin 6) : (freeCol m i).val = m+i.val := rfl

theorem pivotCol_inj (m : Nat) {i j : Fin m} (h : pivotCol m i = pivotCol m j) : i = j := by
  apply Fin.ext
  exact congrArg (fun k : Fin (m+6) => k.val) h

theorem freeCol_inj (m : Nat) {i j : Fin 6} (h : freeCol m i = freeCol m j) : i = j := by
  apply Fin.ext
  have hh := congrArg Fin.val h
  simp only [freeCol_val] at hh
  omega

theorem columns_disjoint (m : Nat) (i : Fin m) (j : Fin 6) :
    pivotCol m i ≠ freeCol m j := by
  intro h
  have hh := congrArg Fin.val h
  simp only [pivotCol_val, freeCol_val] at hh
  omega

theorem columns_exhaust (m : Nat) (j : Fin (m+6)) :
    (∃ i : Fin m, pivotCol m i = j) ∨ (∃ i : Fin 6, freeCol m i = j) := by
  by_cases h : j.val < m
  · exact Or.inl ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  · right
    refine ⟨⟨j.val-m, by omega⟩, Fin.ext ?_⟩
    simp only [freeCol_val]
    omega

def assemble {V : Type u} (m : Nat) (p : Fin m → V) (f : Fin 6 → V)
    (j : Fin (m+6)) : V :=
  if h : j.val < m then p ⟨j.val,h⟩ else f ⟨j.val-m, by omega⟩

@[simp] theorem assemble_pivot {V : Type u} (m : Nat) (p : Fin m → V)
    (f : Fin 6 → V) (i : Fin m) : assemble m p f (pivotCol m i) = p i := by
  have hi := i.isLt
  simp [assemble, hi]

@[simp] theorem assemble_free {V : Type u} (m : Nat) (p : Fin m → V)
    (f : Fin 6 → V) (i : Fin 6) : assemble m p f (freeCol m i) = f i := by
  unfold assemble
  split
  · rename_i h
    simp only [freeCol_val] at h
    omega
  · apply congrArg f
    apply Fin.ext
    simp

theorem assemble_exact {V : Type u} (m : Nat) (x : Fin (m+6) → V) :
    assemble m (fun i => x (pivotCol m i)) (fun i => x (freeCol m i)) = x := by
  funext j
  rcases columns_exhaust m j with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> simp

theorem column_bounds_order (m : Nat) :
    (∀ i j : Fin m, (pivotCol m i).val < (pivotCol m j).val ↔ i.val < j.val) ∧
    (∀ i j : Fin 6, (freeCol m i).val < (freeCol m j).val ↔ i.val < j.val) ∧
    (∀ (i : Fin m) (j : Fin 6), (pivotCol m i).val < (freeCol m j).val) := by
  refine ⟨fun i j => Iff.rfl, fun i j => ?_, fun i j => ?_⟩
  · simp only [freeCol_val]
    omega
  · simp only [pivotCol_val, freeCol_val]
    omega

theorem rrSplitCount (n : Nat) (h : 9 ≤ n) : (3*n-9)+6 = 3*n-3 := by omega

#print axioms columns_exhaust
#print axioms assemble_exact
#print axioms column_bounds_order
#print axioms rrSplitCount
end RR1296D2
