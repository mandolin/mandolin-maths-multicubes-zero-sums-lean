import D6ActualExtraSources
import Mathlib.FieldTheory.Separable
set_option linter.all false
namespace D6ActualJbase
open Polynomial
variable {K : Type*} [Field K]
noncomputable def badConstantShifts (p : K[X]) : Finset K := by
  classical
  exact p.derivative.roots.toFinset.image (fun x=>-p.eval x)
theorem split_shift_separable (p : K[X]) (t : K) (hd : derivative p ≠ 0)
    (hn : p+C t ≠ 0) (hs : (p+C t).Splits) (ht : t ∉ badConstantShifts p) :
    (p+C t).Separable := by
  classical
  by_contra h
  rw [Separable,←gcd_isUnit_iff,isUnit_iff_degree_eq_zero] at h
  obtain ⟨x,hx⟩ := Splits.exists_eval_eq_zero (Splits.of_dvd hs hn (gcd_dvd_left (p+C t) _)) h
  have h1 : ((p+C t).eval x)=0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left _ _) hx
  have h2 : ((derivative (p+C t)).eval x)=0 :=
    eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right _ _) hx
  rw [derivative_add,derivative_C,add_zero] at h2
  apply ht
  unfold badConstantShifts
  apply Finset.mem_image.mpr
  refine ⟨x,Multiset.mem_toFinset.mpr ((mem_roots hd).2 h2),?_⟩
  simp only [eval_add,eval_C] at h1
  linear_combination -h1
theorem any_bad_bound (p : K[X]) : (badConstantShifts p).card ≤ p.derivative.natDegree := by
  classical
  unfold badConstantShifts
  exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
theorem four_shift_polynomial_zero [Infinite K] (f : Fin 4→K[X]) (P : K[X])
    (h : ∀ t : K, (∀ j, t ∉ badConstantShifts (f j)) → P.eval t=0) : P=0 := by
  classical
  let S := Finset.univ.biUnion (fun j : Fin 4=>badConstantShifts (f j))
  have hi : Set.Infinite ((↑S : Set K)ᶜ) := S.finite_toSet.infinite_compl
  apply eq_zero_of_infinite_isRoot
  apply hi.mono
  intro t ht
  exact h t (fun j hj=>ht (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ j,hj⟩))
#print axioms split_shift_separable
#print axioms four_shift_polynomial_zero
end D6ActualJbase


