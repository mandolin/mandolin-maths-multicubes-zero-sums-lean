import RR1296D3ActualSheafStalkConditions
namespace RR1296D3TwistedActualChartCoefficients
open AlgebraicGeometry CategoryTheory Opposite Limits
open RR1296D3ActualAffineNormalForm RR1296D3ActualInfinityAffine RR1296D3ActualAffinePoleSpace
open RR1296D3ActualGluedSectionUnique RR1296D3ActualChartGlobalTwist RR1296D3ActualTwistedSheaf
open RR1296D3ActualSheafGlobalMatching RR1296D3ActualSheafGlobalLinear
open scoped AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
theorem actual_finite_coefficient (n : Nat) (hn : 4≤n) (s : Γ(actualTwistedSheaf K n,⊤)) :
    (actualSheafPoleEquiv K n hn s).val = finiteGlobalEquiv K ((finiteProjection K n).app ⊤ s) := by
  change (actualSheafMatchingEquiv K n s).val.1 = _
  exact globalLinear_fst K n s
theorem actual_infinity_coefficient (n : Nat) (hn : 4≤n) (s : Γ(actualTwistedSheaf K n,⊤)) :
    normalizedInfinityAffine n (normalEquiv (actualSheafPoleEquiv K n hn s).val) =
      infinityGlobalEquiv K ((infinityProjection K n).app ⊤ s) := by
  let pq := actualGlobalMatchingEquiv K n (actualSheafGlobalEquiv K n s)
  have H := congrArg (fun q => q.val.2) (Equiv.apply_symm_apply (gluedSectionsEquiv n hn) pq)
  change normalizedInfinityAffine n (normalEquiv (actualSheafPoleEquiv K n hn s).val) =
    (actualSheafMatchingEquiv K n s).val.2 at H
  exact H.trans (globalLinear_snd K n s)
#print axioms actual_finite_coefficient
#print axioms actual_infinity_coefficient
end RR1296D3TwistedActualChartCoefficients
