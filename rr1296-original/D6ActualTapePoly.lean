import D6ActualResidualMap
import D6ActualSremReadTrue
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def tapePoly (d : Nat) (f : Nat→K) : K[X] :=
  ∑ a : Fin (d+1),monomial a.val (f a.val)
theorem tapePoly_coeff (d : Nat) (f : Nat→K) :
    (tapePoly d f).coeff=truncated d f := by
  funext n
  unfold tapePoly truncated
  simp only [finsetSum_coeff,coeff_monomial]
  by_cases h : n≤d
  · rw [if_pos h]
    let j : Fin (d+1) := ⟨n,by omega⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro k _ hk
      have hkn : n≠k.val := fun en=>hk (Fin.ext en.symm)
      simp [hkn,Ne.symm hkn]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    have hk : n≠k.val := by have := k.isLt; omega
    simp [hk,Ne.symm hk]
theorem actual_residual_quot_as_poly (a b c d e : Nat→K)
    (h : ∀ i,prodResidual a b c d e i=0) :
    let P := fun n=>conv (truncated 80 a) (truncated 80 b) n-conv (truncated 80 c) (truncated 80 d) n
    tapePoly 80 a*tapePoly 80 b-tapePoly 80 c*tapePoly 80 d=tapePoly 81 e*tapePoly 79 (sremTape P e) := by
  dsimp only
  rw [mul_comm (tapePoly 81 e)]
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_sub,coeff_mul_fin,tapePoly_coeff]
  have he := h n
  unfold prodResidual conv at he
  have he' := sub_eq_zero.mp he
  exact he'
#print axioms actual_residual_quot_as_poly
end D6ActualJbase

