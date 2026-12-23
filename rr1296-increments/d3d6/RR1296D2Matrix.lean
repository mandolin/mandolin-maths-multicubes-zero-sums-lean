import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import RR1296D2Core

namespace RR1296D2
open scoped Matrix
open Matrix
variable {K : Type*} {m : ℕ}

def lead (M : Matrix (Fin m) (Fin (m+6)) K) : Matrix (Fin m) (Fin m) K :=
  fun i j => M i (pivotCol m j)

def tail (M : Matrix (Fin m) (Fin (m+6)) K) : Matrix (Fin m) (Fin 6) K :=
  fun i j => M i (freeCol m j)

def freeRead (x : Fin (m+6) → K) : Fin 6 → K := fun i => x (freeCol m i)
def pivotRead (x : Fin (m+6) → K) : Fin m → K := fun i => x (pivotCol m i)

theorem mulFull [Semiring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (p : Fin m → K) (t : Fin 6 → K) :
    M *ᵥ assemble m p t = lead M *ᵥ p + tail M *ᵥ t := by
  funext i
  change (∑ j, M i j * assemble m p t j) =
    (∑ j, lead M i j * p j) + ∑ j, tail M i j * t j
  rw [Fin.sum_univ_add]
  simp only [show (Fin.castAdd 6 : Fin m → Fin (m+6)) = pivotCol m by rfl,
    show (Fin.natAdd m : Fin 6 → Fin (m+6)) = freeCol m by rfl,
    assemble_pivot, assemble_free, lead, tail]

theorem mulRead [Semiring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (x : Fin (m+6) → K) :
    M *ᵥ x = lead M *ᵥ pivotRead x + tail M *ᵥ freeRead x := by
  have h := mulFull M (pivotRead x) (freeRead x)
  rw [show assemble m (pivotRead x) (freeRead x) = x from assemble_exact m x] at h
  exact h

def invForward [Ring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (B : Matrix (Fin m) (Fin m) K) (t : Fin 6 → K) : Fin (m+6) → K :=
  assemble m (-(B *ᵥ (tail M *ᵥ t))) t

@[simp] theorem free_invForward [Ring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (B : Matrix (Fin m) (Fin m) K) (t : Fin 6 → K) :
    freeRead (invForward M B t) = t := by
  funext i
  simp [freeRead, invForward]

theorem invForward_kernel [Ring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (B : Matrix (Fin m) (Fin m) K) (hAB : lead M * B = 1) (t : Fin 6 → K) :
    M *ᵥ invForward M B t = 0 := by
  rw [invForward, mulFull, mulVec_neg,
    mulVec_mulVec (tail M *ᵥ t) (lead M) B, hAB, one_mulVec, neg_add_cancel]

theorem invForward_exact [Ring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (B : Matrix (Fin m) (Fin m) K) (hBA : B * lead M = 1)
    (x : Fin (m+6) → K) (hx : M *ᵥ x = 0) :
    invForward M B (freeRead x) = x := by
  rw [mulRead] at hx
  have h := eq_neg_of_add_eq_zero_left hx
  have h' := congrArg (fun v : Fin m → K => B *ᵥ v) h
  change B *ᵥ (lead M *ᵥ pivotRead x) = B *ᵥ (-(tail M *ᵥ freeRead x)) at h'
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_neg] at h'
  unfold invForward
  rw [← h']
  exact assemble_exact m x

theorem rrPivotKernelChart_exact [Ring K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (B : Matrix (Fin m) (Fin m) K) (hAB : lead M * B = 1) (hBA : B * lead M = 1)
    (x : Fin (m+6) → K) :
    M *ᵥ x = 0 ↔ invForward M B (freeRead x) = x := by
  constructor
  · exact invForward_exact M B hBA x
  · intro h
    rw [← h]
    exact invForward_kernel M B hAB (freeRead x)

def detForward [CommRing K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (t : Fin 6 → K) : Fin (m+6) → K :=
  assemble m (-((lead M).adjugate *ᵥ (tail M *ᵥ t))) ((lead M).det • t)

theorem detForward_kernel [CommRing K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (t : Fin 6 → K) :
    M *ᵥ detForward M t = 0 := by
  rw [detForward, mulFull, mulVec_neg,
    mulVec_mulVec (tail M *ᵥ t) (lead M) (lead M).adjugate, mul_adjugate,
    smul_mulVec, one_mulVec, mulVec_smul, neg_add_cancel]

@[simp] theorem free_detForward [CommRing K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (t : Fin 6 → K) : freeRead (detForward M t) = (lead M).det • t := by
  funext i
  simp [detForward, freeRead]

def detRecover [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (x : Fin (m+6) → K) : Fin 6 → K := (lead M).det⁻¹ • freeRead x

theorem det_parameter_replay [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (h : (lead M).det ≠ 0) (t : Fin 6 → K) :
    detRecover M (detForward M t) = t := by
  simp [detRecover, smul_smul, inv_mul_cancel₀ h]

theorem det_solution_replay [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (h : (lead M).det ≠ 0) (x : Fin (m+6) → K) (hx : M *ᵥ x = 0) :
    detForward M (detRecover M x) = x := by
  let B := (lead M)⁻¹
  have hi : IsUnit (lead M).det := isUnit_iff_ne_zero.mpr h
  have hBA : B * lead M = 1 := Matrix.nonsing_inv_mul _ hi
  have hk := detForward_kernel M (detRecover M x)
  have hfree : freeRead (detForward M (detRecover M x)) = freeRead x := by
    simp [detRecover, smul_smul, mul_inv_cancel₀ h]
  rw [← invForward_exact M B hBA _ hk, hfree, invForward_exact M B hBA _ hx]

noncomputable def detKernelEquiv [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (h : (lead M).det ≠ 0) : (Fin 6 → K) ≃ { x : Fin (m+6) → K // M *ᵥ x = 0 } where
  toFun t := ⟨detForward M t, detForward_kernel M t⟩
  invFun x := detRecover M x.val
  left_inv := det_parameter_replay M h
  right_inv x := Subtype.ext (det_solution_replay M h x.val x.property)

/-- Unscaled inverse-matrix chart, contrasted with the determinant-scaled chart. -/
noncomputable def invKernelEquiv [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (h : (lead M).det ≠ 0) : (Fin 6 → K) ≃ { x : Fin (m+6) → K // M *ᵥ x = 0 } where
  toFun t := ⟨invForward M (lead M)⁻¹ t,
    invForward_kernel M _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)) t⟩
  invFun x := freeRead x.val
  left_inv := free_invForward M _
  right_inv x := Subtype.ext (invForward_exact M _
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)) x.val x.property)

/-- Equality at identical coordinates; the two parametrizations do not
    use the same parameter when the determinant is not one. -/
theorem det_eq_inverse_scaled [Field K] (M : Matrix (Fin m) (Fin (m+6)) K)
    (h : (lead M).det ≠ 0) (t : Fin 6 → K) :
    detForward M t = invForward M (lead M)⁻¹ ((lead M).det • t) := by
  have hi : IsUnit (lead M).det := isUnit_iff_ne_zero.mpr h
  have hk := detForward_kernel M t
  have he := invForward_exact M (lead M)⁻¹ (Matrix.nonsing_inv_mul _ hi) _ hk
  rw [free_detForward] at he
  exact he.symm

#print axioms invKernelEquiv
#print axioms det_eq_inverse_scaled
#print axioms mulFull
#print axioms rrPivotKernelChart_exact
#print axioms detForward_kernel
#print axioms detKernelEquiv
end RR1296D2
