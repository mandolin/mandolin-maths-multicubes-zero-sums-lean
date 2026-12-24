import RR1296D3ActualInfinityDisjoint
import RR1296D3ActualStalkVanishing
namespace RR1296D3ActualPointwiseStalk
open AlgebraicGeometry CategoryTheory Polynomial
open RR1296D3RealSchemeGlue RR1296D3ActualTwistedSheaf RR1296D3ActualPointStalk RR1296D3ActualStalkVanishing
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualNumericalPointInjective RR1296D3ActualInfinityDisjoint
universe u
variable {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
def pointwiseStalkVanish (p : ActualAffine K) (q : InfinityAffine K) (v : actualCurve K) (n : ℕ) : Prop :=
  (∀ a c : K, ∀ h : 4*c^3=a^6-1, fChart K (finitePoint a c h)=v → finiteStalkVanish a c n p) ∧
  (∀ c : K, ∀ h : 4*c^3=1, iChart K (infinityPoint c h)=v → infinityStalkVanish c n q)
theorem pointwiseStalkVanish_zero (p : ActualAffine K) (q : InfinityAffine K) (v : actualCurve K) : pointwiseStalkVanish p q v 0 := by
  constructor
  · intro a c h _; rw [finiteStalkVanish_iff a c h]; simp
  · intro c h _; rw [infinityStalkVanish_iff c h]; simp
theorem pointwiseStalkVanish_finite_iff (p : ActualAffine K) (q : InfinityAffine K) (a c : K) (h : 4*c^3=a^6-1) (n : ℕ) :
    pointwiseStalkVanish p q (fChart K (finitePoint a c h)) n ↔ finiteStalkVanish a c n p := by
  constructor
  · intro H; exact H.1 a c h rfl
  · intro H
    constructor
    · intro a' c' h' he
      have E := actual_finite_coords he
      rcases E with ⟨rfl,rfl⟩; exact H
    · intro c' h' he
      exact False.elim (actual_infinity_not_finite c' h' ⟨finitePoint a c h,he.symm⟩)
theorem pointwiseStalkVanish_infinity_iff (p : ActualAffine K) (q : InfinityAffine K) (c : K) (h : 4*c^3=1) (n : ℕ) :
    pointwiseStalkVanish p q (iChart K (infinityPoint c h)) n ↔ infinityStalkVanish c n q := by
  constructor
  · intro H; exact H.2 c h rfl
  · intro H
    constructor
    · intro a' c' h' he
      exact False.elim (actual_infinity_not_finite c h ⟨finitePoint a' c' h',he⟩)
    · intro c' h' he
      have E := actual_infinity_coords he
      subst c'; exact H
#print axioms pointwiseStalkVanish_zero
#print axioms pointwiseStalkVanish_finite_iff
#print axioms pointwiseStalkVanish_infinity_iff
end RR1296D3ActualPointwiseStalk
