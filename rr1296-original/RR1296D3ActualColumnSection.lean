import RR1296D3ActualAffinePoleSpace
namespace RR1296D3ActualColumnSection
open Polynomial Multicubes RR1296D3ActualAffineNormalForm RR1296D3ActualBoundedNormalForm
open RR1296D3ActualAffinePoleSpace RR1296D3ActualMonomialBasis RR1296D3Bridge
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
def monomialPairEquiv (n : Nat) (hn : 4≤n) :
    (Σ j : Fin 3, Fin (n-2*j.val+1)) ≃ admissibleMonomial n where
  toFun s := chartIndex n hn s.1 s.2
  invFun a := ⟨⟨a.val.2,a.property.1⟩,⟨a.val.1,by
    change a.val.1 < n-2*a.val.2+1
    have H := a.property.2
    omega⟩⟩
  left_inv := by rintro ⟨j,a⟩; rfl
  right_inv := by intro a; rfl
theorem actualColumnPoleSpace_monomial (b : RRLabel) (v : Fin (rrColumnCount (rrN b)) → K) :
    (actualColumnPoleSpaceEquiv b v).val =
      ∑ j, algebraMap (Polynomial K) (ActualAffine K)
        (Polynomial.C (v j)*Polynomial.X^(pickedMonomial b j).1) *
        (AdjoinRoot.root (actualCurvePoly (K:=K)))^(pickedMonomial b j).2 := by
  classical
  rw [actualColumnPoleSpace_value]
  change (∑ j : Fin 3, algebraMap (Polynomial K) (ActualAffine K)
    (boundedPolys (rrN b) (actual_rrN_bound b) (fun a => v ((actualMonomialEquiv b).symm a)) j) *
    (AdjoinRoot.root (actualCurvePoly (K:=K)))^j.val)=_
  unfold boundedPolys
  simp only [map_sum,Finset.sum_mul]
  simp_rw [← C_mul_X_pow_eq_monomial]
  rw [← Fintype.sum_sigma']
  let e := (monomialPairEquiv (rrN b) (actual_rrN_bound b)).trans (actualMonomialEquiv b).symm
  apply Fintype.sum_equiv e
  intro s
  have H : pickedMonomial b (e s) = (s.2.val,s.1.val) := by
    have h := congrArg Subtype.val ((actualMonomialEquiv b).apply_symm_apply
      (monomialPairEquiv (rrN b) (actual_rrN_bound b) s))
    exact h
  rw [H]
  rfl
#print axioms actualColumnPoleSpace_monomial
end RR1296D3ActualColumnSection

