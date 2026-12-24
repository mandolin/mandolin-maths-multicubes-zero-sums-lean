import RR1296D2Matrix

namespace RR1296D2
open scoped Matrix

variable {K : Type*} {m c : ℕ}

/-- Reindex without permutation or change of coordinate values. -/
def normalizeMatrix (e : m+6 = c) (M : Matrix (Fin m) (Fin c) K) :
    Matrix (Fin m) (Fin (m+6)) K := fun i j => M i (Fin.cast e j)

def toOriginal (e : m+6 = c) (x : Fin (m+6) → K) :
    Fin c → K := fun j => x (Fin.cast e.symm j)

def fromOriginal (e : m+6 = c) (x : Fin c → K) :
    Fin (m+6) → K := fun j => x (Fin.cast e j)

theorem mul_toOriginal [Semiring K] (e : m+6 = c) (M : Matrix (Fin m) (Fin c) K)
    (x : Fin (m+6) → K) :
    M *ᵥ toOriginal e x = normalizeMatrix e M *ᵥ x := by
  subst c
  rfl

@[simp] theorem from_toOriginal (e : m+6 = c) (x : Fin (m+6) → K) :
    fromOriginal e (toOriginal e x) = x := by
  subst c
  rfl

@[simp] theorem to_fromOriginal (e : m+6 = c) (x : Fin c → K) :
    toOriginal e (fromOriginal e x) = x := by
  subst c
  rfl

def leadingOriginal (e : m+6 = c) (i : Fin m) : Fin c :=
  Fin.cast e (pivotCol m i)

def trailingOriginal (e : m+6 = c) (i : Fin 6) : Fin c :=
  Fin.cast e (freeCol m i)

@[simp] theorem leadingOriginal_val (e : m+6 = c) (i : Fin m) :
    (leadingOriginal e i).val = i.val := rfl

@[simp] theorem trailingOriginal_val (e : m+6 = c) (i : Fin 6) :
    (trailingOriginal e i).val = m+i.val := rfl

theorem originalColPartition (e : m+6 = c) :
    (∀ (i : Fin m) (j : Fin 6), leadingOriginal e i ≠ trailingOriginal e j) ∧
    (∀ j : Fin c, (∃ i, leadingOriginal e i = j) ∨ (∃ i, trailingOriginal e i = j)) := by
  subst c
  exact ⟨columns_disjoint m, columns_exhaust m⟩

def originalDetForward [CommRing K] (e : m+6 = c) (M : Matrix (Fin m) (Fin c) K)
    (t : Fin 6 → K) : Fin c → K := toOriginal e (detForward (normalizeMatrix e M) t)

def originalDetRecover [Field K] (e : m+6 = c) (M : Matrix (Fin m) (Fin c) K)
    (x : Fin c → K) : Fin 6 → K := detRecover (normalizeMatrix e M) (fromOriginal e x)

theorem originalDetForward_kernel [CommRing K] (e : m+6 = c)
    (M : Matrix (Fin m) (Fin c) K) (t : Fin 6 → K) :
    M *ᵥ originalDetForward e M t = 0 := by
  rw [originalDetForward, mul_toOriginal]
  exact detForward_kernel _ _

theorem originalDet_parameter_replay [Field K] (e : m+6 = c)
    (M : Matrix (Fin m) (Fin c) K) (h : (lead (normalizeMatrix e M)).det ≠ 0)
    (t : Fin 6 → K) :
    originalDetRecover e M (originalDetForward e M t) = t := by
  simpa only [originalDetForward, originalDetRecover, from_toOriginal]
    using det_parameter_replay (normalizeMatrix e M) h t

theorem originalDet_solution_replay [Field K] (e : m+6 = c)
    (M : Matrix (Fin m) (Fin c) K) (h : (lead (normalizeMatrix e M)).det ≠ 0)
    (x : Fin c → K) (hx : M *ᵥ x = 0) :
    originalDetForward e M (originalDetRecover e M x) = x := by
  have hx' : normalizeMatrix e M *ᵥ fromOriginal e x = 0 := by
    rw [← mul_toOriginal, to_fromOriginal, hx]
  simp only [originalDetForward, originalDetRecover,
    det_solution_replay _ h _ hx', to_fromOriginal]

/-- Equivalent to the original, unreordered kernel, not a normalized quotient. -/
noncomputable def originalDetKernelEquiv [Field K] (e : m+6 = c)
    (M : Matrix (Fin m) (Fin c) K) (h : (lead (normalizeMatrix e M)).det ≠ 0) :
    (Fin 6 → K) ≃ { x : Fin c → K // M *ᵥ x = 0 } where
  toFun t := ⟨originalDetForward e M t, originalDetForward_kernel e M t⟩
  invFun x := originalDetRecover e M x.val
  left_inv := originalDet_parameter_replay e M h
  right_inv x := Subtype.ext (originalDet_solution_replay e M h x.val x.property)

#print axioms originalColPartition
#print axioms originalDetForward_kernel
#print axioms originalDetKernelEquiv
end RR1296D2
