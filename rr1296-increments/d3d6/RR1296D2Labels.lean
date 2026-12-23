import D3IsolatedLabels
import RR1296D2Transport

namespace RR1296D2
open D3Isolated
open scoped Matrix

abbrev rrM (b : RRLabel) := 3 * rrN b - 9
abbrev rrC (b : RRLabel) := 3 * rrN b - 3

theorem rrN_ge9 (b : RRLabel) : 9 ≤ rrN b := by
  change 9 ≤ 6 + (11 + Multicubes.rrWeight b) / 3
  omega

theorem rrColumnCountSplit (b : RRLabel) : rrM b + 6 = rrC b :=
  rrSplitCount (rrN b) (rrN_ge9 b)

def rrFixedPivotCol (b : RRLabel) : Fin (rrM b) → Fin (rrC b) :=
  leadingOriginal (rrColumnCountSplit b)

def rrFixedFreeCol (b : RRLabel) : Fin 6 → Fin (rrC b) :=
  trailingOriginal (rrColumnCountSplit b)

theorem rrFixedPivot_matches (b : RRLabel) (cols : Fin (rrM b) → Fin (rrC b))
    (h : ∀ j, (cols j).val = j.val) : cols = rrFixedPivotCol b := by
  funext j
  apply Fin.ext
  exact h j

theorem rrFixedColPartition (b : RRLabel) :
    (∀ i j, rrFixedPivotCol b i ≠ rrFixedFreeCol b j) ∧
    (∀ j, (∃ i, rrFixedPivotCol b i = j) ∨ (∃ i, rrFixedFreeCol b i = j)) :=
  originalColPartition (rrColumnCountSplit b)

theorem rrFixedColOrder (b : RRLabel) :
    (∀ i j, (rrFixedPivotCol b i).val < (rrFixedPivotCol b j).val ↔ i.val < j.val) ∧
    (∀ i j, (rrFixedFreeCol b i).val < (rrFixedFreeCol b j).val ↔ i.val < j.val) ∧
    (∀ i j, (rrFixedPivotCol b i).val < (rrFixedFreeCol b j).val) :=
  column_bounds_order (rrM b)

/-- This is definitionally the square submatrix of a rectangular library chart
    at rrFixedPivotCol; no pivot search or coefficient transformation. -/
def rrLeadingBlock {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrM b)) (Fin (rrC b)) K) : Matrix (Fin (rrM b)) (Fin (rrM b)) K :=
  lead (normalizeMatrix (rrColumnCountSplit b) M)

theorem rrLeadingBlock_entry {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrM b)) (Fin (rrC b)) K) (i j : Fin (rrM b)) :
    rrLeadingBlock b M i j = M i (rrFixedPivotCol b j) := rfl

def rrFreeBlock {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrM b)) (Fin (rrC b)) K) : Matrix (Fin (rrM b)) (Fin 6) K :=
  tail (normalizeMatrix (rrColumnCountSplit b) M)

theorem rrFreeBlock_entry {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrM b)) (Fin (rrC b)) K) (i : Fin (rrM b)) (j : Fin 6) :
    rrFreeBlock b M i j = M i (rrFixedFreeCol b j) := rfl

noncomputable def rrLabelDetKernelEquiv {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrM b)) (Fin (rrC b)) K) (h : (rrLeadingBlock b M).det ≠ 0) :
    (Fin 6 → K) ≃ { x : Fin (rrC b) → K // M *ᵥ x = 0 } :=
  originalDetKernelEquiv (rrColumnCountSplit b) M h

#print axioms rrFixedColPartition
#print axioms rrFixedColOrder
#print axioms rrLabelDetKernelEquiv
end RR1296D2
